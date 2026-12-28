import pathlib, re, subprocess, sys

forbidden = re.compile(
    r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|"
    r"sorryAx|ofReduceBool|ofReduceNat|skipKernelTC|opaque|partial|constant|trustCompiler|csimp|lcProof)\b"
)

def strip_comments(source):
    """Remove Lean line and nested block comments. Keep token boundaries and line numbers."""
    out = []
    i = depth = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
            out.append(" ")
        elif depth:
            if source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
        elif source.startswith("--", i):
            i = source.find("\n", i)
            if i < 0:
                break
        elif source.startswith("'\"'", i):
            out.append(" ")
            i += 3
        elif source[i] == '"':
            # Treat comment delimiters inside strings as data.
            i += 1
            while i < len(source) and source[i] != '"':
                if source[i] == "\n":
                    out.append("\n")
                i += 2 if source[i] == "\\" else 1
            if i >= len(source):
                raise ValueError("unclosed string")
            out.append(" ")
            i += 1
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError("unclosed block comment")
    return "".join(out)

def scan():
    sample = '/- outer /- opaque -/ sorry -/ -- axiom\n"--" /- partial -/ unsafe'
    if forbidden.findall(strip_comments(sample)) != ["unsafe"]:
        raise RuntimeError("comment scanner self-test failed")
    for term in ("sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat"):
        if not forbidden.search(strip_comments(term)):
            raise RuntimeError(f"unrecognized forbidden reference {term}")
    paths = [p for p in sorted([*pathlib.Path(".").glob("*.lean"), *pathlib.Path("K5").rglob("*.lean")])
             if ".lake" not in p.parts and ".git" not in p.parts]
    if not paths:
        raise RuntimeError("no Lean sources")
    errors = []
    for p in paths:
        src = strip_comments(p.read_text(encoding="utf-8"))
        for line, row in enumerate(src.splitlines(), 1):
            for hit in forbidden.finditer(row):
                errors.append(f"{p}:{line}: {hit.group()}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {len(paths)} Lean sources")

decls = [
    "K5.Stahl.upper",
    "K5.Stahl.lower_many",
    "K5.Schrijver.schrijver_chromatic_lower_bound",
    "K5.hm_bound",
    "K5.deep_loss",
    "K5.two_loss",
    "K5.three_loss",
    "K5.weighted_four_residues",
    "K5.weighted_defects",
    "K5.constant_defects",
    "K5.finite_equivalence",
    "K5.fixed_equivalence",
    "K5.tucker_balance",
    "K5.three_units_weighted",
    "K5.through_twelve",
    "K5.twelve_constant",
    "K5.kg12_5_66_eq_160",
    "K5.four_support",
    "K5.support_four_weighted",
    "K5.support_reduction",
    "K5.support_fixed_reduction",
    "K5.off_core",
    "K5.omissions23",
    "K5.Prefix.large_exclusion",
    "K5.indep_five",
    "K5.restrict_deep_general",
    "K5.graph_exclusion",
    "K5.minimal_reduction",
    "K5.small_orders",
    "K5.bounded_reduction",
    "K5.forty_six_equivalence",
    "K5.full_iff_last",
    "K5.last_iff_46",
    "K5.test_count",
    "K5.thirteen_range",
    "K5.lone_count",
    "K5.point_required",
    "K5.point_incidence",
    "K5.spike_shape",
    "K5.forty_one_and_spikes",
    "K5.obstruction_equivalence",
    "K5.row_equivalence",
    "K5.visibility_iff",
    "K5.visibility_three",
    "K5.visibility_uniform_trade",
    "K5.visibility_four_trade",
    "K5.last_iff_visibility_twelve",
    "K5.last_iff_visibility",
    "K5.Tight.lower",
    "K5.Tight.replacement",
    "K5.Tight.minimal",
    "K5.gain_price_general",
    "K5.gain_price",
    "K5.Limit.shape",
    "K5.Limit.thirteen_excluded",
    "K5.twelve_reduction",
    "K5.forty_one_of_local",
    "K5.last_iff_41_of_local",
    "K5.V0_card",
    "K5.request_obstruction",
    "K5.request_deficient",
    "K5.unit12_of_request_cover",
    "K5.Prefix.omissions42_of_cover",
    "K5.Prefix.pair19",
    "K5.Prefix.pair21",
    "K5.Prefix.match_rate",
    "K5.Prefix.sparse_both",
    "K5.Prefix.four13_of_cover",
    "K5.CoverChecks.local_estimates",
    "K5.forty_one_of_covers",
    "K5.Template.rows12",
    "K5.Template.rows13",
    "K5.Template.prescribed",
    "K5.Template.transitive",
    "K5.Template.ordinary",
    "K5.Template.weighted",
    "K5.Template.sufficient",
    "K5.Template.reduction",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}

def verify_reports(output):
    report = re.compile(
        r"^'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
        r"does not depend on any axioms)\.?\s*$", re.M)
    if len(set(decls)) != len(decls):
        raise RuntimeError("Duplicate declaration in audit list")
    seen = set()
    for name, body in report.findall(output):
        if name not in decls or name in seen:
            raise SystemExit(f"Unexpected or duplicate report for {name}")
        seen.add(name)
        extra = {x.strip() for x in body.split(",") if x.strip()} - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms on {name}: {extra}")
    if seen != set(decls):
        raise SystemExit(f"Missing reports for {set(decls) - seen}")
    print(f"Checked axiom reports for {len(seen)} declarations")

specification = r'''import K5

namespace Verification
open scoped Classical
abbrev Five (n : ℕ) := {A : Finset (Fin n) // A.card = 5}
def Legal {n t : ℕ} (d : Five n → ℕ) (P : Five n → Finset (Fin t)) : Prop :=
  (∀ A, (P A).card = d A) ∧
    (∀ ⦃A B : Five n⦄, Disjoint A.val B.val → Disjoint (P A) (P B))

def Optimum {n : ℕ} (d : Five n → ℕ) (b : ℕ) : Prop :=
  (∃ P : Five n → Finset (Fin b), Legal d P) ∧
    ∀ t : ℕ, ∀ P : Five n → Finset (Fin t), Legal d P → b ≤ t

def Weighted : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ (w : Fin n → ℕ) (q r : ℕ), 1 ≤ r → r ≤ 5 →
    Optimum (n:=n) (fun A => 5*q+r + A.val.sum w) ((∑ i, w i) + n*q + (n-10) + 2*r)

def Last : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ Q : ℕ, 1 ≤ Q →
    Optimum (n:=n) (fun _ => 5*Q-4) (Q*n-8)

example {n : ℕ} (hn : 10 ≤ n) (w : Fin n → ℕ)
    (Q j : ℕ) (hQ : 1 ≤ Q) (hj : j ≤ 3) :
    Optimum (n:=n) (fun A => 5*Q-j + A.val.sum w) ((∑ i, w i) + (Q*n-2*j)) :=
  K5.weighted_defects hn w Q j hQ hj

example {n : ℕ} (hn : 10 ≤ n) (w : Fin n → ℕ) (q r : ℕ)
    (hr : 2 ≤ r) (h5 : r ≤ 5) :
    Optimum (n:=n) (fun A => 5*q+r + A.val.sum w) ((∑ i,w i) + n*q + (n-10) + 2*r) :=
  K5.weighted_four_residues hn w q r hr h5

example {n : ℕ} (hn : 10 ≤ n) (hu : n ≤ 12) (w : Fin n → ℕ)
    (q r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Optimum (n:=n) (fun A => 5*q+r + A.val.sum w) ((∑ i,w i) + n*q + (n-10) + 2*r) :=
  K5.through_twelve hn hu w q r hr h5

example : Optimum (n:=12) (fun _ => 66) 160 := K5.kg12_5_66_eq_160

example {n : ℕ} (hn : 10 ≤ n) (w : Fin n → ℕ)
    (hs : (Finset.univ.filter fun i => w i ≠ 0).card ≤ 4)
    (r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Optimum (n:=n) (fun A => r + A.val.sum w) ((∑ i,w i)+(n-10)+2*r) := by
  apply K5.support_four_weighted hn w _ r hr h5
  refine le_trans (Finset.card_le_card ?_) hs
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact hi

example : Weighted ↔ Last := K5.full_iff_last
example : Last ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 47 →
    Optimum (n:=n) (fun _ => 46) (10*n-8) := K5.last_iff_46
example (hc : K5.CoverChecks) : Last ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 47 →
    Optimum (n:=n) (fun _ => 41) (9*n-8) := K5.forty_one_of_covers hc

end Verification

'''

if __name__ == "__main__":
    scan()
    snippet = specification + "".join(f"#print axioms {d}\n" for d in decls)
    res = subprocess.run(["lake", "env", "lean", "--stdin"], input=snippet,
                         text=True, capture_output=True)
    print(res.stdout)
    if res.stderr:
        print(res.stderr, file=sys.stderr)
    res.check_returncode()
    verify_reports(res.stdout)
