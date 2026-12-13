import RCompress.Algorithms.ZeroPlans

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic

def choices (p : Prices) (prev : Option Nat) (n : Nat) (table : Table) :=
  (available p prev 0 (min n 10)).filterMap (attempt p table n)

def best (p : Prices) (prev : Option Nat) (n : Nat) (table : Table) :=
  (choices p prev n table).minOn? Quote.price

def build (p : Prices) : Nat → Table
  | 0 => #[some zero]
  | n+1 =>
    let table := build p n
    table.push (best p (some 0) (n+1) table)

def head (p : Prices) (table : Table) : Nat → Option Quote
  | 0 => some zero
  | n+1 => best p none (n+1) table

variable {r : Run} {p : Prices} {n m : Nat} {prev : Option Nat} {table : Table}
  {q : Quote}

theorem ten (disabled : p 18 = 0) (ok : Allowed p prev r) : r.count ≤ 10 := by
  obtain ⟨pos,⟨small,_⟩,fit⟩ := ok
  have no : r.symbol ≠ 18 := by intro eq;rw [eq,disabled] at pos;omega
  unfold Run.count countBits at *
  repeat' first | omega | split | split at fit

theorem same (disabled : p 18 = 0) :
    q ∈ choices p prev n table ↔ q ∈ candidates p prev 0 n table := by
  rw [choices,candidates,List.mem_filterMap,List.mem_filterMap]
  constructor
  · rintro ⟨r,hit,eq⟩
    obtain ⟨ok,w,le⟩ := available_iff.mp hit
    exact ⟨r,available_iff.mpr ⟨ok,w,Nat.le_trans le (Nat.min_le_left ..)⟩,eq⟩
  · rintro ⟨r,hit,eq⟩
    obtain ⟨ok,w,le⟩ := available_iff.mp hit
    exact ⟨r,available_iff.mpr ⟨ok,w,Nat.le_min.mpr ⟨le,ten disabled ok⟩⟩,eq⟩

/-- Query any already computed suffix of a longer table. -/
theorem prefix_candidates (ok : Table.Valid table p 0 m) (le : n ≤ m) :
    ∃ short, Table.Valid short p 0 n ∧
      candidates p prev 0 (n+1) short = candidates p prev 0 (n+1) table := by
  let short := table.extract 0 (n+1)
  have size := ok.1
  have read (j : Nat) (fit : j ≤ n) : Table.get short j = Table.get table j := by
    simp [Table.get,short,show j < min (n+1) table.size by omega,show j < table.size by omega]
  refine ⟨short,⟨by simp [short,size];omega,fun i h => ?_⟩,?_⟩
  · rw [read i h];exact ok.2 i (by omega)
  · have eq (r : Run) : attempt p short (n+1) r = attempt p table (n+1) r := by
      rw [attempt,attempt,read _ (by have := r.positive;omega)]
    simp [candidates,funext eq]

theorem best_ok (disabled : p 18 = 0) (ok : Table.Valid table p 0 m) (le : n ≤ m) :
    Best p prev (List.replicate (n+1) 0) (best p prev (n+1) table) := by
  obtain ⟨short,valid,eq⟩ := prefix_candidates (prev := prev) ok le
  constructor
  · intro _ hit
    apply candidate_sound valid
    rw [eq]
    exact (same disabled).mp (List.minOn?_mem hit)
  · intro rs plan
    obtain ⟨z,mem,price⟩ := candidate_covers valid plan
    rw [eq] at mem
    have present := (same disabled).mpr mem
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem present),
      Nat.le_trans (List.apply_minOn_le_of_mem present) price⟩

theorem valid (disabled : p 18 = 0) (m : Nat) : Table.Valid (build p m) p 0 m := by
  induction m with
  | zero =>
    refine ⟨rfl,?_⟩
    intro k le
    rw [show k = 0 by omega];exact empty_best
  | succ m ih =>
    rw [build]
    refine ⟨by simp [ih.1],?_⟩
    intro j le
    by_cases same : j = m+1
    · subst j
      rw [Table.get,Array.getElem?_push,ite_eq_left ih.1.symm]
      exact best_ok disabled ih (Nat.le_refl _)
    · have eq : Table.get ((build p m).push (best p (some 0) (m+1) (build p m))) j =
          Table.get (build p m) j := by simp [Table.get,Array.getElem?_push,ih.1,same]
      rw [eq]
      exact ih.2 _ (by omega)

theorem head_ok (disabled : p 18 = 0) (ok : Table.Valid table p 0 m) (le : n ≤ m) :
    Best p none (List.replicate n 0) (head p table n) := by
  cases n with
  | zero => exact empty_best
  | succ n => exact best_ok disabled ok (by omega)

end RCompress.Deflate.Describe.Zeros
