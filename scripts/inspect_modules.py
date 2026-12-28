"""Run at the root of the built companion repository with Python 3.9+."""
from pathlib import Path
import subprocess

sources = [p for p in Path(".").glob("*.lean") if p.name != "lakefile.lean"]
sources.extend(Path("K5").rglob("*.lean"))
modules = sorted(".".join(p.with_suffix("").parts) for p in sources)
if len(modules) != 143 or len(set(modules)) != len(modules):
    raise SystemExit("Expected 143 distinct project modules")
snippet = "import Lean\nimport K5\n"
snippet += r'''
open Lean in
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[MODULES]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut theorems := 0
  let mut used : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    let mut count := 0
    for ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Axiom declaration {ci.name}"
      if let .thmInfo _ := ci then count := count + 1
      for ax in (← collectAxioms ci.name) do
        unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
        unless used.contains ax do used := used.push ax
    IO.println s!"{m} {data.constants.size} {count}"
    total := total + data.constants.size
    theorems := theorems + count
  IO.println s!"TOTAL {modules.size} {total} {theorems}"
  IO.println s!"AXIOMS {used}"
'''.replace("MODULES", ", ".join("`" + m for m in modules))
subprocess.run(["lake", "env", "lean", "--stdin"], input=snippet, text=True, check=True)

