import RCompress.Algorithms.DualBisect

namespace RCompress.Brotli.Run.Dual
open Wire PrefixCode

def peak (bs : List Piece) :=
  let c := model bs
  bisect c 0 (top c)

theorem optimum (bs : List Piece) :
    Valid (model bs) (peak bs) ∧
    (∀ p, gain (model bs) p ≤ (peak bs).score) ∧
    (peak bs).probes ≤ (top (model bs)+1).log2+1 := by
  have found := exact_search (model bs) 0 (top (model bs))
  refine ⟨found.observed,?_,found.work _ Nat.lt_log2_self⟩
  intro p
  by_cases small : p ≤ top (model bs)
  · exact found.optimal _ (Nat.zero_le _) (by omega)
  · rw [outside (volume bs) (by omega)]
    exact Nat.zero_le _

theorem rounded (p : Nat) (ws : List Nat) :
    predict p ws = 2+2*span ws + (gain (model (pieces 8 ws)) p + 31)/32 := by
  rw [predict,gain,exact];omega

/-- A one-probe comparison price. Estimate the number of commands
    with the largest repeat suffix. Multiply by 23/16 as a fixed
    rational approximation to the continuous entropy multiplier. -/
def seed (bs : List Piece) : Nat :=
  let count := (bs.map fun b =>
    let k := budget b.before b.value b.size
    directCount b.before b.value b.size k + k).sum
  (23*count+8)/16

def once (bs : List Piece) :=
  let p := seed bs
  sample p (tangent p (model bs))

abbrev Policy := List Piece → Peak

def Correct (choose : Policy) := ∀ bs, Valid (model bs) (choose bs)

theorem best_ok : Correct peak := fun bs => (optimum bs).1

theorem once_ok : Correct once := fun _ => sample_ok _ _

def candidates (ws : List Nat) :=
  (Tiny.support ws).length > 4 && (FlatCost.detect ws).isNone

def test (choose : Policy) (n : Nat) (ws : List Nat) :=
  let explicit := Aux.trim ws
  let base := Write.Train.floor n
  if candidates explicit then
    let tested := choose (pieces 8 explicit)
    (max base (2 + 2*span explicit + (tested.score+31)/32),tested.probes)
  else (base,0)

theorem test_bound {choose : Policy} (ok : Correct choose) (n : Nat) (ws : List Nat) :
    (test choose n ws).1 = bound (choose (pieces 8 (Aux.trim ws))).price n ws := by
  by_cases yes : candidates (Aux.trim ws) = true
  · have proof := yes
    simp [candidates] at proof
    obtain ⟨lo,no⟩ := proof
    have pay := ok (pieces 8 (Aux.trim ws))
    simp only [test,yes,↓reduceIte,bound,no,ne_eq,not_true_eq_false,or_false,
      Nat.not_le_of_lt lo,rounded,show (choose _).score = _ from pay]
  · simp [candidates] at yes
    have shape : (Tiny.support (Aux.trim ws)).length ≤ 4 ∨ FlatCost.detect (Aux.trim ws) ≠ none := by grind
    simp only [test,bound,shape,↓reduceIte]
    rw [ite_eq_right (by simpa [candidates] using yes)]

theorem dominates (n p : Nat) (ws : List Nat) : bound p n ws ≤ (test peak n ws).1 := by
  rw [test_bound best_ok]
  have best := (optimum (pieces 8 (Aux.trim ws))).2.1 p
  have chosen := (optimum (pieces 8 (Aux.trim ws))).1
  unfold Valid at chosen
  simp only [bound,rounded]
  split <;> omega

theorem certified {n : Nat} {ws : List Nat} {c : Code} {xs : Bits}
    (fit : Fits ws 15) (full : used ws 15 = 32768) (size : ws.length ≤ n)
    (read : (prefixCode n).accepts c xs) (shape : Aux.Has c ws)
    {choose : Policy} (choice : Correct choose) :
    (test choose n ws).1 ≤ xs.length := by
  rw [test_bound choice]
  exact sound fit full size read shape _

end RCompress.Brotli.Run.Dual
