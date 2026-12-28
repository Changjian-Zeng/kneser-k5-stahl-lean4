import K5.Grid
import Mathlib.Tactic.IntervalCases
namespace K5.Shadow
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def LocalRow (n a z : ℕ) : Prop :=
  ∀ A : Finset (Finset (Fin (n-1))), (A : Set (Finset (Fin (n-1)))).Sized (n-6) →
    a < A.card → A.card ≤ limit n → A.card + z ≤ (Finset.shadow^[(n-6)-4] A).card

theorem local_check {n a z : ℕ} (hn : 13 ≤ n)
    (J : List (ℕ × ℕ)) (W : List (Finset (Fin (n-1))))
    (hv : validColexWitnesses (n-6) ((n-6)-4) J W)
    (hc : covers (a+1) (limit n) z J) : LocalRow n a z := by
  intro A hs hl hr
  exact (covers_sound hc hl hr).trans (evalJumps_colex_sound (by omega) J W hv A hs)

def p2 (n : ℕ) := (n-6).choose 4 + (n-7).choose 3 - 2
def p3 (n : ℕ) := (n-5).choose 4 - (n-5)

private def shortJ13 : List (ℕ × ℕ) := [(207,309),(199,294),(131,260),(129,259),(65,192),(53,181),(29,126),(13,105),(9,90),(8,70),(4,69),(3,65),(2,55)]
private def shortW13 : List (Finset (Fin 12)) :=
  [{0,1,2,4,5,9,10},
   {1,3,5,6,7,8,10},
   {0,1,3,4,5,7,10},
   {0,1,2,3,5,7,10},
   {0,1,2,3,4,8,9},
   {0,2,3,4,6,7,9},
   {0,2,3,5,6,7,8},
   {0,1,3,4,5,6,8},
   {0,1,2,3,4,5,8},
   {1,2,3,4,5,6,7},
   {0,1,2,3,5,6,7},
   {0,1,2,3,4,6,7},
   {0,1,2,3,4,5,7}]
private theorem valid13 :
    validColexWitnesses 7 3 shortJ13 shortW13 := by decide +kernel

private def shortJ14 : List (ℕ × ℕ) := [(220,442),(205,435),(95,322),(94,321),(45,210),(18,197),(10,161),(9,126),(4,125),(3,120),(2,105)]
private def shortW14 : List (Finset (Fin 13)) :=
  [{0,1,2,5,6,7,9,11},
   {0,1,2,4,5,6,9,11},
   {0,1,2,3,6,7,9,10},
   {1,2,3,4,5,7,9,10},
   {2,3,4,5,6,7,8,9},
   {0,1,2,3,4,5,8,9},
   {0,1,2,3,4,5,6,9},
   {1,2,3,4,5,6,7,8},
   {0,1,2,3,4,6,7,8},
   {0,1,2,3,4,5,7,8},
   {0,1,2,3,4,5,6,8}]
private theorem valid14 :
    validColexWitnesses 8 4 shortJ14 shortW14 := by decide +kernel

private def shortJ15 : List (ℕ × ℕ) := [(314,659),(243,614),(143,493),(67,442),(24,322),(11,266),(10,210),(4,209),(3,203),(2,182)]
private def shortW15 : List (Finset (Fin 14)) :=
  [{1,2,3,4,5,7,9,10,12},
   {0,2,3,4,5,6,8,9,12},
   {1,2,3,4,5,6,9,10,11},
   {0,1,2,3,4,6,7,9,11},
   {0,1,2,4,5,6,7,9,10},
   {0,1,2,3,4,5,6,7,10},
   {1,2,3,4,5,6,7,8,9},
   {0,1,2,3,4,5,7,8,9},
   {0,1,2,3,4,5,6,8,9},
   {0,1,2,3,4,5,6,7,9}]
private theorem valid15 :
    validColexWitnesses 9 5 shortJ15 shortW15 := by decide +kernel

private def shortJ16 : List (ℕ × ℕ) := [(423,935),(342,908),(202,714),(96,660),(31,493),(12,414),(11,330),(4,329),(3,322),(2,294)]
private def shortW16 : List (Finset (Fin 15)) :=
  [{0,1,2,3,4,5,9,10,11,13},
   {0,1,2,3,4,5,6,7,11,13},
   {2,3,4,5,6,7,8,10,11,12},
   {0,1,2,3,5,6,8,9,10,12},
   {0,1,2,3,4,5,6,9,10,11},
   {0,1,2,3,4,5,6,7,8,11},
   {1,2,3,4,5,6,7,8,9,10},
   {0,1,2,3,4,5,6,8,9,10},
   {0,1,2,3,4,5,6,7,9,10},
   {0,1,2,3,4,5,6,7,8,10}]
private theorem valid16 :
    validColexWitnesses 10 6 shortJ16 shortW16 := by decide +kernel

private def shortJ17 : List (ℕ × ℕ) := [(554,1287),(453,1276),(267,1001),(133,935),(39,714),(13,615),(12,495),(4,494),(3,486),(2,450)]
private def shortW17 : List (Finset (Fin 16)) :=
  [{0,1,3,4,6,7,8,10,11,12,14},
   {0,1,2,3,5,6,7,9,10,12,14},
   {0,1,2,4,6,7,8,10,11,12,13},
   {0,2,3,4,6,7,8,9,10,11,13},
   {0,1,2,4,5,6,7,8,10,11,12},
   {0,1,2,3,4,5,6,7,8,9,12},
   {1,2,3,4,5,6,7,8,9,10,11},
   {0,1,2,3,4,5,6,7,9,10,11},
   {0,1,2,3,4,5,6,7,8,10,11},
   {0,1,2,3,4,5,6,7,8,9,11}]
private theorem valid17 :
    validColexWitnesses 11 7 shortJ17 shortW17 := by decide +kernel

private def shortJ18 : List (ℕ × ℕ) := [(641,1728),(344,1365),(179,1342),(48,1001),(14,880),(13,715),(4,714),(3,705),(2,660)]
private def shortW18 : List (Finset (Fin 17)) :=
  [{0,1,2,4,6,7,8,9,10,12,13,15},
   {0,1,2,3,4,5,8,10,11,12,13,14},
   {0,2,3,4,5,6,7,8,9,10,13,14},
   {0,1,2,3,4,5,6,8,10,11,12,13},
   {0,1,2,3,4,5,6,7,8,9,10,13},
   {1,2,3,4,5,6,7,8,9,10,11,12},
   {0,1,2,3,4,5,6,7,8,10,11,12},
   {0,1,2,3,4,5,6,7,8,9,11,12},
   {0,1,2,3,4,5,6,7,8,9,10,12}]
private theorem valid18 :
    validColexWitnesses 12 8 shortJ18 shortW18 := by decide +kernel

private def shortJ19 : List (ℕ × ℕ) := [(433,1820),(235,1807),(58,1365),(15,1221),(14,1001),(4,1000),(3,990),(2,935)]
private def shortW19 : List (Finset (Fin 18)) :=
  [{0,2,3,5,6,7,8,9,11,12,13,14,15},
   {0,1,2,4,5,6,7,8,10,11,12,14,15},
   {0,1,3,4,5,6,7,8,9,11,12,13,14},
   {0,1,2,3,4,5,6,7,8,9,10,11,14},
   {1,2,3,4,5,6,7,8,9,10,11,12,13},
   {0,1,2,3,4,5,6,7,8,9,11,12,13},
   {0,1,2,3,4,5,6,7,8,9,10,12,13},
   {0,1,2,3,4,5,6,7,8,9,10,11,13}]
private theorem valid19 :
    validColexWitnesses 13 9 shortJ19 shortW19 := by decide +kernel

private def shortJ20 : List (ℕ × ℕ) := [(536,2380),(302,2366),(69,1820),(16,1651),(15,1365),(4,1364),(3,1353),(2,1287)]
private def shortW20 : List (Finset (Fin 19)) :=
  [{0,1,2,4,5,6,8,9,11,12,13,14,15,16},
   {0,1,2,3,6,7,8,9,10,11,12,13,15,16},
   {0,1,2,3,4,5,7,8,9,11,12,13,14,15},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,15},
   {1,2,3,4,5,6,7,8,9,10,11,12,13,14},
   {0,1,2,3,4,5,6,7,8,9,10,12,13,14},
   {0,1,2,3,4,5,6,7,8,9,10,11,13,14},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,14}]
private theorem valid20 :
    validColexWitnesses 14 10 shortJ20 shortW20 := by decide +kernel

private def shortJ21 : List (ℕ × ℕ) := [(654,3060),(381,3059),(81,2380),(17,2184),(16,1820),(4,1819),(3,1807),(2,1729)]
private def shortW21 : List (Finset (Fin 20)) :=
  [{0,1,2,3,4,5,7,8,11,12,13,14,15,16,17},
   {0,1,2,3,4,6,7,8,9,10,11,13,15,16,17},
   {1,2,3,4,5,6,7,8,9,10,12,13,14,15,16},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,16},
   {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15},
   {0,1,2,3,4,5,6,7,8,9,10,11,13,14,15},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,14,15},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,15}]
private theorem valid21 :
    validColexWitnesses 15 11 shortJ21 shortW21 := by decide +kernel

private def shortJ22 : List (ℕ × ℕ) := [(788,3876),(473,3875),(94,3060),(18,2835),(17,2380),(4,2379),(3,2366),(2,2275)]
private def shortW22 : List (Finset (Fin 21)) :=
  [{0,2,3,4,5,7,8,9,10,12,13,14,15,16,17,18},
   {0,1,2,3,4,6,7,8,10,11,12,13,14,16,17,18},
   {0,1,2,3,5,6,7,8,9,10,12,13,14,15,16,17},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17},
   {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16}]
private theorem valid22 :
    validColexWitnesses 16 12 shortJ22 shortW22 := by decide +kernel

private def shortJ23 : List (ℕ × ℕ) := [(939,4845),(579,4844),(108,3876),(19,3620),(18,3060),(4,3059),(3,3045),(2,2940)]
private def shortW23 : List (Finset (Fin 22)) :=
  [{1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,18,19},
   {1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19},
   {0,1,2,3,4,5,6,7,9,10,12,13,14,15,16,17,18},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18},
   {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17}]
private theorem valid23 :
    validColexWitnesses 17 13 shortJ23 shortW23 := by decide +kernel

private def shortJ24 : List (ℕ × ℕ) := [(1108,5985),(700,5985),(123,4845),(20,4556),(19,3876),(4,3875),(3,3860),(2,3740)]
private def shortW24 : List (Finset (Fin 23)) :=
  [{0,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20},
   {0,1,2,3,5,6,7,8,9,10,11,13,14,15,17,18,19,20},
   {0,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,19},
   {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18}]
private theorem valid24 :
    validColexWitnesses 18 14 shortJ24 shortW24 := by decide +kernel

private def shortJ25 : List (ℕ × ℕ) := [(1296,7315),(837,7315),(139,5985),(21,5661),(20,4845),(4,4844),(3,4828),(2,4692)]
private def shortW25 : List (Finset (Fin 24)) :=
  [{0,1,2,4,5,6,8,9,10,11,13,14,15,16,17,18,19,20,21},
   {0,1,3,4,5,6,8,9,10,11,12,13,14,15,16,18,19,20,21},
   {0,1,2,3,4,6,7,8,9,10,11,13,14,15,16,17,18,19,20},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20},
   {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19}]
private theorem valid25 :
    validColexWitnesses 19 15 shortJ25 shortW25 := by decide +kernel

theorem local2 {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 25) : LocalRow n 1 (p2 n) := by
  interval_cases n
  · exact local_check (by decide) _ _ valid13 (by decide +kernel)
  · exact local_check (by decide) _ _ valid14 (by decide +kernel)
  · exact local_check (by decide) _ _ valid15 (by decide +kernel)
  · exact local_check (by decide) _ _ valid16 (by decide +kernel)
  · exact local_check (by decide) _ _ valid17 (by decide +kernel)
  · exact local_check (by decide) _ _ valid18 (by decide +kernel)
  · exact local_check (by decide) _ _ valid19 (by decide +kernel)
  · exact local_check (by decide) _ _ valid20 (by decide +kernel)
  · exact local_check (by decide) _ _ valid21 (by decide +kernel)
  · exact local_check (by decide) _ _ valid22 (by decide +kernel)
  · exact local_check (by decide) _ _ valid23 (by decide +kernel)
  · exact local_check (by decide) _ _ valid24 (by decide +kernel)
  · exact local_check (by decide) _ _ valid25 (by decide +kernel)

theorem local3 {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 25) : LocalRow n 2 (p3 n) := by
  interval_cases n
  · exact local_check (by decide) _ _ valid13 (by decide +kernel)
  · exact local_check (by decide) _ _ valid14 (by decide +kernel)
  · exact local_check (by decide) _ _ valid15 (by decide +kernel)
  · exact local_check (by decide) _ _ valid16 (by decide +kernel)
  · exact local_check (by decide) _ _ valid17 (by decide +kernel)
  · exact local_check (by decide) _ _ valid18 (by decide +kernel)
  · exact local_check (by decide) _ _ valid19 (by decide +kernel)
  · exact local_check (by decide) _ _ valid20 (by decide +kernel)
  · exact local_check (by decide) _ _ valid21 (by decide +kernel)
  · exact local_check (by decide) _ _ valid22 (by decide +kernel)
  · exact local_check (by decide) _ _ valid23 (by decide +kernel)
  · exact local_check (by decide) _ _ valid24 (by decide +kernel)
  · exact local_check (by decide) _ _ valid25 (by decide +kernel)

end K5.Shadow
