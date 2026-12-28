import K5.Weighted.Shortfall

/-!
# Equality certificates for the four-colour obstruction

A bit records a proved equality or inequality between two names. The
inference rules are transitivity, substitution into a disequality, and
the exclusion of a rainbow triangle witnessed by a heavy request.

At positions `slot i j` and `slot i j + 1` we store equality and
disequality, respectively. The initial facts encode disjoint light
pairs. Bit `r` of mask `i` asserts disjointness from heavy vertex `r`.
Both collections of facts are checked against the actual vertices.

A step number has the form `i + 32*j + 1024*k + 32768*r`.
The conclusion concerns the pair `i,j` with `k` as the intermediate
name. Values 0 and 1 of `r` select the first two rules. Larger values
specify the heavy vertex `r-2` for the third rule. Branches and leaves
refer to the pair `i,j` by the number `32*i+j`.
-/

namespace K5.Request

def masks : List ℕ := [21025,32771,98310,229388,196632,131088,21027,102,204,408,272,21089,1728,3456,2304,22049,15360,10240,29217,24576,21025]

def avoids (i r : ℕ) := decide (r < 18) && (masks[i]?.getD 0).testBit r

def initial : ℕ := 53288612836681723300179425848682483751439048378111522933706320288561660729714942858890704459552092134989708734289850164977799584250185647043771512384230225241486336007335817702493666906914929557358845191294796825972204916283691120683926604549841073777305957973951801314175896573620381153975373221721451598965657433358598727596301945242110286295085645653558389572287214742791002218251157504

def slot (i j : ℕ) := 2 * (32 * max i j + min i j)

def put (s b : ℕ) := s ||| 2^b

def inferStep (s i j k r : ℕ) :=
  if r = 0 then
    if s.testBit (slot i k) && s.testBit (slot j k) then put s (slot i j) else s
  else if r = 1 then
    if s.testBit (slot i k) && s.testBit (slot j k+1) then put s (slot i j+1) else s
  else
    if s.testBit (slot i k+1) && s.testBit (slot j k+1) &&
        avoids i (r-2) && avoids j (r-2) && avoids k (r-2)
    then put s (slot i j) else s

def step (s t : ℕ) := inferStep s (t%32) (t/32%32) (t/1024%32) (t/32768)

inductive Tree where
  | leaf (e : ℕ)
  | fork (e : ℕ) (yes no : Tree)
  | chain (steps : List ℕ) (next : Tree)

def check (s : ℕ) : Tree → Bool
  | .leaf e => s.testBit (slot (e/32%32) (e%32)) && s.testBit (slot (e/32%32) (e%32)+1)
  | .fork e yes no =>
    check (put s (slot (e/32%32) (e%32))) yes &&
    check (put s (slot (e/32%32) (e%32)+1)) no
  | .chain steps next => check (steps.foldl step s) next

end K5.Request
