import RCompress.Formats.Shared.Masks.ActiveTable

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

namespace Inspect

def run : List Transform → Bool × Nat
  | [] => (false,0)
  | x::xs =>
    if fullWord x then (true,1)
    else let t := run xs; (t.1,t.2+1)

theorem spec (xs : List Transform) :
    (run xs).1 = xs.any fullWord ∧ (run xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    cases h : fullWord x <;> simp [run,h,ih.1,ih.2]

def tests (l : Library) (i : Nat) := (run (l.group i).toList).2

theorem value (l : Library) (i : Nat) :
    (run (l.group i).toList).1 = (l.group i).any fullWord ∧ tests l i ≤ (l.group i).size := by
  simpa only [Array.any_toList,Array.length_toList,tests] using spec (l.group i).toList

def paid (cost : Nat → Nat) (keys : List Nat) (n : Nat) :=
  ((List.range n).map fun i => if i ∈ keys then cost i else 0).sum

theorem extra (cost : Nat → Nat) (keys : List Nat) (n x : Nat) :
    paid cost (x::keys) n =
    paid cost keys n + if x < n ∧ x ∉ keys then cost x else 0 := by
  induction n with
  | zero => simp [paid]
  | succ n ih =>
    have next (xs : List Nat) : paid cost xs (n+1) =
        paid cost xs n + if n ∈ xs then cost n else 0 := by
      simp [paid,List.range_succ]
    rw [next,next,ih]
    simp only [List.mem_cons]
    rcases Nat.lt_trichotomy x n with lt|rfl|gt
    · simp [Nat.ne_of_gt lt,lt,Nat.lt_succ_of_lt lt];omega
    · by_cases h : x ∈ keys <;> simp [h]
    · simp [Nat.ne_of_lt gt,Nat.not_lt.mpr gt,Nat.not_lt.mpr (Nat.le_of_lt gt)]

def saved (cost : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if x ∈ xs then cost x else 0)+saved cost xs

theorem exactCount (cost : Nat → Nat) (n : Nat) (keys : List Nat)
    (ok : ∀ x ∈ keys, x < n) :
    paid cost keys n + saved cost keys = (keys.map cost).sum := by
  induction keys with
  | nil => simp [paid,saved,List.map_const']
  | cons x xs ih =>
    have h := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    have lt := ok x List.mem_cons_self
    rw [extra,saved,List.map_cons,List.sum_cons]
    by_cases hx : x ∈ xs <;> simp [hx,lt] <;> omega

theorem invoked (l : Library) (bs : List Binding) (i : Nat) :
    i ∈ bs.map l.index ↔ 0 < demand (touched l bs) i := by rw [named,List.mem_map]

theorem balance (l : Library) (bs : List Binding) :
    let keys := bs.map l.index
    paid (tests l) keys l.arity + saved (tests l) keys = (keys.map (tests l)).sum := by
  apply exactCount
  intro i hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
  exact l.fits b

end Inspect

end RCompress.Shared.Masks
