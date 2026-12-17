import RCompress.Formats.Zstd.Catalogue.Allocation.FixedDefault

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

/-- Cartesian power before the independent injectivity filter. -/
def vectors (pool : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (vectors pool n).flatMap (fun row => pool.map (fun i => i::row))

def candidates (fs : List Frame) (ids pool : List Nat) :=
  (vectors pool ids.length).filter (fun xs =>
    decide (xs.Nodup ∧ (Locked fs ids → 0 ∉ xs)))

variable {xs ids pool : List Nat} {n : Nat} {fs : List Frame}

theorem memVectors : xs ∈ vectors pool n ↔ xs.length = n ∧ xs ⊆ pool := by
  induction n generalizing xs with
  | zero => simp [vectors];grind
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons i xs =>
      simp only [vectors,List.mem_flatMap,List.mem_map,List.cons.injEq,ih,List.length_cons,
        List.cons_subset]
      grind

theorem sizeVectors (pool : List Nat) (n : Nat) : (vectors pool n).length = pool.length^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    have times (rows : List (List Nat)) :
        (rows.flatMap (fun row => pool.map (fun i => i::row))).length = rows.length*pool.length := by
      induction rows with
      | nil => simp
      | cons row rows ih =>
        rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
          Nat.add_comm]
    rw [vectors,times,ih,Nat.pow_succ]

theorem memCandidates : xs ∈ candidates fs ids pool ↔
    xs.length = ids.length ∧ xs ⊆ pool ∧ xs.Nodup ∧ (Locked fs ids → 0 ∉ xs) := by
  simp only [candidates,List.mem_filter,memVectors,decide_eq_true_eq,and_assoc]

theorem complete (uniq : ids.Nodup) {f : Route} :
    Legal fs ids pool f ↔
      ∃ xs ∈ candidates fs ids pool, pairUp ids xs = f := by
  constructor
  · rintro ⟨⟨⟨distinct,inside⟩,unchanged⟩,safe⟩
    refine ⟨ids.map f,memCandidates.mpr ⟨List.length_map f,inside,distinct,safe⟩,?_⟩
    have same := pairImage (pool := ids.map f) uniq (by simp)
    rw [List.take_of_length_le (by simp : (ids.map f).length ≤ ids.length)] at same
    funext i
    by_cases used : i ∈ ids
    · exact List.map_inj_left.mp same _ used
    · rw [pairOther used,unchanged i used];rfl
  · rintro ⟨row,found,rfl⟩
    obtain ⟨len,inside,distinct,safe⟩ := memCandidates.mp found
    have image := pairImage (pool := row) uniq (Nat.le_of_eq len.symm)
    rw [List.take_of_length_le (Nat.le_of_eq len)] at image
    rw [Legal,Feasible,Injects,image]
    exact ⟨⟨⟨distinct,inside⟩,fun _ miss => pairOther miss _⟩,safe⟩

end RCompress.Zstd.Catalogue.Allocation
