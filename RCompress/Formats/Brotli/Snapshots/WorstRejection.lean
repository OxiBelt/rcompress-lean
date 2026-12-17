import RCompress.Formats.Brotli.Snapshots.PeakReads

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

theorem lastChild (w : Weight) {rs : List State} (pos : 0 < rs.length)
    (good : ∀ r ∈ rs, 0 < w r) :
    0 < size w rs ∧ ∃ r ∈ rs, ∃ c, ∀ d,
      defer w rs (size w rs-1+d) = (some (r,w r-1+d),c) := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    have high := good x List.mem_cons_self
    refine ⟨by rw [size_cons];omega,?_⟩
    by_cases endList : xs = []
    · subst xs
      exact ⟨x,List.mem_cons_self,0,fun d => by simp [size,defer]⟩
    obtain ⟨lo,r,h,c,law⟩ := ih (List.length_pos_iff.mpr endList)
      (fun y hy => good y (List.mem_cons_of_mem _ hy))
    refine ⟨r,List.mem_cons_of_mem x h,c+1,?_⟩
    intro d
    have notLt : ¬(w x + size w xs - 1 + d < w x) := by omega
    have rem : w x + size w xs - 1 + d - w x = size w xs-1+d := by omega
    simp only [defer,ite_eq_right endList,size_cons,ite_eq_right notLt,rem,law]

def pathOf (t : Table) : Nat → State → Nat → List State
  | 0, _, _ => []
  | n+1, q, i =>
    match (defer (t n) (edges n q) i).1 with
    | none => []
    | some (r,j) => r::pathOf t n r j

variable {n : Nat} {t : Table} {q : State}

theorem finalPath (ok : Sound t n) (v : Valid q) (d : Nat) :
    let i := mass n q-1
    pathOf t n q (i+d) = pathOf t n q i ∧
    (traverse t n q (i+d)).2 = (traverse t n q i).2 := by
  induction n generalizing q with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have good (r) (h : r ∈ edges n q) : 0 < t n r := by
      rw [ok n (Nat.lt_succ_self _) _ (reachable v h)]
      exact positive ..
    obtain ⟨_,r,h,c,law⟩ := lastChild (t n) (branch n q).1 good
    rw [roomEq ok v] at law
    have v' := reachable v h
    have bound := ok n (Nat.lt_succ_self _) r v'
    have right := law 0
    simp only [Nat.add_zero] at right
    obtain ⟨path,work⟩ := ih (descend ok (Nat.le_succ _)) v'
    simp only [pathOf,traverse,law d,right,bound,path,work,and_self]

theorem allInputs (t : Table) (n : Nat) {q : State} (v : Valid q) (i : Nat) :
    (traverse t n q i).2 ≤ peak .decoder n q := by
  obtain ⟨xs,rfl,eq⟩ := simulation t n q i
  rw [eq];exact bounds .decoder xs v

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
