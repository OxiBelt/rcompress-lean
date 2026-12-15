import RCompress.Algorithms.CutArithmetic
import RCompress.Experiments.BatchPeak

namespace RCompress.Deflate.Describe.Number.Cut

def attempts (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  if Range p w n then
    if skip p n then 1 else 1+(take p w seed n (n/138)).length
  else (take p w seed n 0).length

def work (p : Prices) (xs : List Nat) :=
  ((batches xs).map fun b => attempts p b.value false b.size).sum

theorem full (p : Prices) (w : Nat) (seed : Bool) {n : Nat} (pos : 0 < n) :
    attempts p w seed n ≤ n := by
  rw [attempts]
  split
  next live =>
    have := live.2.2
    split
    · exact pos
    · rw [take,List.length_take];omega
  next => rw [take,List.length_take];omega

theorem improves (p : Prices) (w n : Nat) :
    attempts p w false n ≤ Finite.attempts p w n := by
  simp only [attempts,take,List.length_take,Finite.attempts]
  split
  · split <;> omega
  · omega

theorem bounds (p : Prices) (xs : List Nat) :
    work p xs ≤ xs.length ∧ work p xs ≤ Finite.queries p xs := by
  have step (bs : List Batch) :
      (bs.map (fun b => attempts p b.value false b.size)).sum ≤ (bs.map Batch.size).sum ∧
      (bs.map (fun b => attempts p b.value false b.size)).sum ≤
        (bs.map (fun b => Finite.attempts p b.value b.size)).sum := by
    induction bs with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact ⟨Nat.add_le_add (full _ _ _ (Nat.zero_lt_succ _)) ih.1,
        Nat.add_le_add (improves ..) ih.2⟩
  have h := step (batches xs)
  rw [Joint.batch_size] at h
  exact h

theorem cap {b : Dynamic.Books} (ok : Dynamic.CountsOK b) (p : Prices) :
    work p (b.literals++b.distances) ≤ 318 := by
  apply Nat.le_trans (bounds ..).1
  rw [List.length_append]
  unfold Dynamic.CountsOK at ok;omega

set_option maxRecDepth 4096 in
theorem tight :
    work (prices Finite.Test.exampleMeta)
      (Finite.Test.exampleBook.literals++Finite.Test.exampleBook.distances) = 318 := by
  decide +kernel

end RCompress.Deflate.Describe.Number.Cut
