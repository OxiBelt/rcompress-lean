import RCompress.Algorithms.HeaderPieces

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic

def casesAt (prev : Option Nat) (w k : Nat) := (options prev w k).length

def Batch.work (b : Batch) :=
  casesAt none b.value b.size +
    ((List.range' 1 b.more).map fun k => casesAt (some b.value) b.value k).sum

def work (xs : List Nat) := ((batches xs).map Batch.work).sum

theorem generated (prev : Option Nat) (w n : Nat) :
    casesAt prev w n ≤ if n < 3 then 1 else if w ≠ 0 then 5 else 141 := by
  have eq : available (fun _ => 1) prev w n = options prev w n := by simp [available]
  rw [casesAt,← eq]
  exact trial_limit ..

theorem trials (prev : Option Nat) (w n : Nat) :
    casesAt prev w n ≤ if w = 0 then 141 else 5 := by
  have le := generated prev w n
  by_cases eq : w = 0 <;> simp [eq] at * <;> split at le <;> omega

theorem map_total {α : Type} (f : α → Nat) (xs : List α) (k : Nat) (ok : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ k*xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
    have := ih rest
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem Batch.limit (b : Batch) :
    b.work ≤ (if b.value = 0 then 141 else 5) * b.size := by
  rw [work,size,Nat.mul_succ,Nat.add_comm (_*b.more)]
  apply Nat.add_le_add (trials ..)
  simpa only [List.length_range'] using map_total
    (fun k => casesAt (some b.value) b.value k) (List.range' 1 b.more)
      (if b.value = 0 then 141 else 5) (fun k _ => trials ..)

theorem total_bound (xs : List Nat) :
    work xs ≤ 141*xs.count 0 + 5*(xs.length - xs.count 0) := by
  have statement (bs : List Batch) :
      let ws := bs.flatMap Batch.expand
      (bs.map Batch.work).sum + 5*ws.count 0 ≤ 141*ws.count 0 + 5*ws.length := by
    induction bs with
    | nil => simp
    | cons y ys ih =>
      have := y.limit
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.count_append]
      have cnt : y.expand.count 0 = if y.value = 0 then y.size else 0 := by
        simp [Batch.expand,List.count_replicate]
      rw [cnt,show y.expand.length = y.size by simp [Batch.expand]]
      by_cases eq : y.value = 0 <;> simp only [eq,↓reduceIte] at * <;> omega
  have := statement (batches xs)
  simp only [decode_batches] at this
  rw [work]
  omega

theorem setup_bound (xs : List Nat) :
    work xs ≤ 141*xs.length ∧ work xs ≤ DP.allRuns.length*xs.length := by
  have := total_bound xs
  have := List.count_le_length (a := 0) (l := xs)
  rw [DP.all_count]
  omega

end RCompress.Deflate.Describe
