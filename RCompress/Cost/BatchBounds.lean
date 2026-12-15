import RCompress.Formats.Deflate.ArithmeticWriter
import RCompress.Cost.JointHeader

namespace RCompress.Deflate.Describe.Finite
open RCompress.Deflate.Dynamic

def attempts (p : Prices) (w n : Nat) :=
  if Number.Range p w n then
    if Number.skip p n then 1 else 1+(Number.lanes p w false n (n/138)).length
  else (Number.lanes p w false n 0).length

def startCharge (xs : List Nat) := if xs.head? = some 0 then 1 else 0
def queries (p : Prices) (xs : List Nat) :=
  ((batches xs).map fun b => attempts p b.value b.size).sum
def zeroCount (xs : List Nat) :=
  ((batches xs).map fun b => if b.value = 0 then 1 else 0).sum

theorem upper (p : Prices) (w n : Nat) :
    attempts p w (n+1) ≤ n+1 + 5*(if w = 0 then 1 else 0) := by
  by_cases zero : w = 0
  · rw [attempts,ite_eq_left zero]
    split
    next live =>
      have := live.2.2
      have := Number.few p w false (n+1) ((n+1)/138)
      split <;> omega
    next => have := Number.few p w false (n+1) 0;omega
  · simp [attempts,Number.lanes,Number.Range,zero]

theorem count (p : Prices) (xs : List Nat) :
    queries p xs ≤ xs.length+5*zeroCount xs ∧ 2*zeroCount xs ≤ xs.length+startCharge xs := by
  cases xs with
  | nil => simp [queries,zeroCount,batches]
  | cons w ws =>
    have rest := count p (ws.drop (span w ws))
    have cap := upper p w (span w ws)
    have size := congrArg List.length (after w ws).1
    rw [List.length_append,List.length_replicate] at size
    rw [queries,zeroCount,batches,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    simp only [queries,zeroCount,startCharge,Batch.size,List.length_cons,List.head?_cons,Option.some.injEq]
      at rest ⊢
    by_cases eq : w = 0
    · have diff : (ws.drop (span w ws)).head? ≠ some 0 := eq ▸ (after w ws).2
      rw [ite_eq_right diff] at rest
      rw [ite_eq_left eq] at cap
      rw [ite_eq_left eq]
      omega
    · split at rest <;> rw [ite_eq_right eq] at cap ⊢ <;> omega
termination_by xs.length
decreasing_by subst_vars;simp;omega

theorem budget (p : Prices) (xs : List Nat) :
    queries p xs ≤ xs.length+5*((xs.length+1)/2) := by
  have := count p xs
  unfold startCharge at this
  split at this <;> omega

theorem cap {b : Books} (valid : CountsOK b) (p : Prices) :
    queries p (b.literals++b.distances) ≤ 1113 := by
  have h := budget p (b.literals++b.distances)
  rw [List.length_append] at h
  unfold CountsOK at valid
  omega

end RCompress.Deflate.Describe.Finite
