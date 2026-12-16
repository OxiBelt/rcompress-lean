import RCompress.Formats.Zstd.Reverse.IdentityDebt

namespace RCompress.Zstd.Backward.Cost
open LZ

def span (xs : List Tagged) := (xs.map fun x => x.1.size).sum

def adequate (xs : List Tagged) := ∀ x ∈ xs, 1+2*request x.1 ≤ x.1.size

def tokens (q : Cube) (k : Link) := slots q + extra q k

def bytes (q : Cube) (k : Link) := 3*slots q + extra q k

variable {xs : List Tagged} {q : Cube} {k : Link}

theorem counts (xs : List Tagged) : copies xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [copies,List.map_cons,List.sum_cons,← copies,List.length_cons]
    cases x.1 <;> rw [request] <;> omega

theorem footprint (ok : adequate xs) : xs.length+2*copies xs ≤ span xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ⟨a,b⟩ := List.forall_mem_cons.mp ok
    have := ih b
    rw [copies,List.map_cons,List.sum_cons,← copies,List.length_cons,span,
      List.map_cons,List.sum_cons,← span]
    omega

theorem lower (hit : compile xs = some (q,k)) : tokens q k ≤ xs.length := by
  have le := bound xs
  rw [hit] at le
  change slots q ≤ copies xs at le
  by_cases hard : 0 < extra q k
  · have one : extra q k = 1 := by unfold extra at hard ⊢;split at hard <;> simp_all
    cases xs with
    | nil =>
      have zero : copies [] = 0 := rfl
      unfold extra at hard
      split at hard <;> omega
    | cons x xs =>
      have step := flat (t := x.1) (v := x.2) (x := compile xs) hit hard
      have cost := Nat.le_trans (bound xs) (counts xs)
      rw [tokens,one,List.length_cons];omega
  · have room := counts xs
    rw [tokens];omega

theorem source (hit : compile xs = some (q,k)) (ok : adequate xs) : bytes q k ≤ span xs := by
  have le := bound xs
  rw [hit] at le
  change slots q ≤ copies xs at le
  have len := lower hit
  have use := footprint ok
  unfold tokens at len
  unfold bytes
  omega

end RCompress.Zstd.Backward.Cost
