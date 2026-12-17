import RCompress.Formats.Brotli.Snapshots.WorstRejection

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

def last : List State → State
  | [] => (0,0)
  | r::rs => if rs = [] then r else last rs

theorem lastMem {rs : List State} (h : 0 < rs.length) : last rs ∈ rs := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    by_cases e : rs = []
    · rw [last,ite_eq_left e];exact List.mem_cons_self
    · rw [last,ite_eq_right e]
      exact List.mem_cons_of_mem _ (ih (List.length_pos_iff.mpr e))

theorem lastStep (w : Weight) {rs : List State} (pos : 0 < rs.length)
    (good : ∀ r ∈ rs, 0 < w r) {i : Nat} (large : size w rs ≤ i) :
    ∃ j, w (last rs) ≤ j ∧ defer w rs i = (some (last rs,j),rs.length-1) := by
  induction rs generalizing i with
  | nil => contradiction
  | cons r rs ih =>
    rw [size_cons] at large
    by_cases e : rs = []
    · subst rs
      exact ⟨i,by rw [last,ite_eq_left rfl];omega,by simp [defer,last]⟩
    · have length := List.length_pos_iff.mpr e
      obtain ⟨j,h,eq⟩ := ih length (fun x hx => good x (List.mem_cons_of_mem _ hx))
        (by omega : size w rs ≤ i-w r)
      refine ⟨j,by rwa [last,ite_eq_right e],?_⟩
      have over : ¬i < w r := by omega
      simp only [last,ite_eq_right e,defer,ite_eq_right over,eq,List.length_cons]
      rw [show rs.length-1+1 = rs.length+1-1 by omega]

def excess : Nat → State → Nat
  | 0, _ => 0
  | n+1, q =>
    let rs := edges n q
    rs.length-1+excess n (last rs)

theorem late {n : Nat} {q : State} {t : Table} {i : Nat} (ok : Sound t n)
    (valid : Valid q) (outside : mass n q ≤ i) :
    (traverse t n q i).2 = excess n q := by
  induction n generalizing q i with
  | zero => rfl
  | succ n ih =>
    rw [←roomEq ok valid] at outside
    have pos := (branch n q).1
    have all (r) (h : r ∈ edges n q) : 0 < t n r := by
      rw [ok n (Nat.lt_succ_self _) _ (reachable valid h)]
      exact positive ..
    obtain ⟨j,far,eq⟩ := lastStep (t n) pos all outside
    have v := reachable valid (lastMem pos)
    rw [ok n (Nat.lt_succ_self _) _ v] at far
    simp only [traverse,excess,eq,ih (descend ok (Nat.le_succ _)) v far]

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
