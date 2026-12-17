import RCompress.Formats.Brotli.Snapshots.PairLanguage

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

theorem fromTail {n : Nat} {q r : State} {p : Pair} (h : r ∈ edges n q)
    (mem : p ∈ language n r) :
    arrival (tail (emit q p)) = r := by
  rw [cancel,recover h ((mem_iff ..).mp mem)]

theorem separate {n : Nat} {q r s : State} (a : r ∈ edges n q) (b : s ∈ edges n q)
    (ne : r ≠ s) {x y : Pair} (hx : x ∈ (language n r).map (emit q))
    (hy : y ∈ (language n s).map (emit q)) : x ≠ y := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  intro eq
  apply ne
  rw [←fromTail a hp,←fromTail b hz,eq]

theorem distinct (n : Nat) (q : State) : (language n q).Nodup := by
  induction n generalizing q with
  | zero => simp [language]
  | succ n ih =>
    rw [language,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (ih r)
      intro x y ne eq
      exact ne (congrArg tail eq)
    · refine List.Pairwise.imp_of_mem ?_ (unique n q)
      intro r s a b ne x hx y hy
      exact separate a b ne hx hy

/-- Any duplicate-free enumeration against the byte semantics has
    exactly the same size as the edge-language oracle. -/
theorem sameSize {n : Nat} {q : State} {ps : List Pair} (nodup : ps.Nodup)
    (spec : ∀ p, p ∈ ps ↔ Possible n q p) :
    ps.length = (language n q).length := by
  have eq (p : Pair) : p ∈ ps ↔ p ∈ language n q := (spec p).trans (mem_iff ..).symm
  exact Nat.le_antisymm (nodup.length_le_of_subset (fun p h => (eq p).mp h))
    ((distinct n q).length_le_of_subset (fun p h => (eq p).mpr h))

end RCompress.Brotli.Snapshots
