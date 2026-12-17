import RCompress.Formats.Brotli.Snapshots.FirstFlags

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

/-- An ordered family of half-open intervals with nonnegative widths. -/
abbrev Weight := State → Nat

def lower (w : Weight) (q : State) : List State → Nat
  | [] => 0
  | r::rs => if q = r then 0 else w r + lower w q rs

def size (w : Weight) (rs : List State) := (rs.map w).sum

def locate (w : Weight) : List State → Nat → Option (State × Nat)
  | [], _ => none
  | r::rs, i => if i < w r then some (r,i) else locate w rs (i-w r)

theorem size_cons (w : Weight) (r : State) (rs : List State) :
    size w (r::rs) = w r+size w rs := rfl

theorem room {w : Weight} {r : State} {j : Nat} {rs : List State}
    (inList : r ∈ rs) (small : j < w r) :
    lower w r rs + j < size w rs ∧ locate w rs (lower w r rs+j) = some (r,j) := by
  induction rs with
  | nil => contradiction
  | cons t ts ih =>
    by_cases eq : r=t
    · subst t
      rw [lower,ite_eq_left rfl,Nat.zero_add,size_cons,locate,ite_eq_left small]
      exact ⟨by omega,rfl⟩
    · have a := ih ((List.mem_cons.mp inList).resolve_left eq)
      rw [lower,ite_eq_right eq,size_cons,locate,ite_eq_right (by omega)]
      rw [show w t + lower w r ts + j - w t = lower w r ts+j by omega]
      exact ⟨by omega,a.2⟩

theorem covers {w : Weight} {i : Nat} {rs : List State}
    (small : i < size w rs) :
    ∃ r ∈ rs, ∃ j, j < w r ∧ locate w rs i = some (r,j) := by
  induction rs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i small)
  | cons t ts ih =>
    rw [locate]
    split
    next lt => exact ⟨t,List.mem_cons_self,i,lt,rfl⟩
    next hi =>
      rw [size_cons] at small
      obtain ⟨r,h,j,fit,eq⟩ := ih (i := i-w t) (by omega)
      exact ⟨r,List.mem_cons_of_mem _ h,j,fit,eq⟩

theorem beyond {w : Weight} {i : Nat} {rs : List State} (bad : size w rs ≤ i) :
    locate w rs i = none := by
  induction rs generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [size_cons] at bad
    rw [locate,ite_eq_right (by omega),ih (by omega)]

theorem position {w : Weight} {i j : Nat} {r : State} {rs : List State}
    (nd : rs.Nodup) (hit : locate w rs i = some (r,j)) :
    r ∈ rs ∧ j < w r ∧ lower w r rs + j = i := by
  induction rs generalizing i with
  | nil => contradiction
  | cons t ts ih =>
    rw [locate] at hit
    split at hit
    next small =>
      cases hit
      exact ⟨List.mem_cons_self,small,by simp [lower]⟩
    next large =>
      obtain ⟨outside,rest⟩ := List.nodup_cons.mp nd
      obtain ⟨inTail,within,place⟩ := ih rest hit
      have diff : r ≠ t := fun h => outside (h ▸ inTail)
      refine ⟨List.mem_cons_of_mem _ inTail,within,?_⟩
      rw [lower,ite_eq_right diff]
      omega

end Ordinal

end RCompress.Brotli.Snapshots
