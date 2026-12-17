import RCompress.Formats.Brotli.Snapshots.PrefixWork

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

theorem front (r : State) (rs : List State) :
    probes r (r::rs) = min 1 rs.length := by simp [probes,skipped,lower]

theorem behind {r x : State} {rs : List State} (h : r ∈ rs) (ne : r ≠ x) :
    probes r (x::rs) = probes r rs+1 := by
  have pos := List.length_pos_of_mem h
  simp only [probes,skipped,lower,ite_eq_right ne,List.length_cons]
  omega

theorem path (w : Weight) {rs : List State} (nonempty : rs ≠ []) (nd : rs.Nodup) (i : Nat) :
    ∃ r ∈ rs, ∃ j, defer w rs i = (some (r,j),probes r rs) := by
  induction rs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x,List.mem_cons_self,i,by simp [defer,front]⟩
    rw [List.nodup_cons] at nd
    rw [defer,ite_eq_right empty]
    dsimp only
    split
    next =>
      have len := List.length_pos_iff.mpr empty
      exact ⟨x,List.mem_cons_self,i,by rw [front,Nat.min_eq_left len]⟩
    next =>
      obtain ⟨r,h,j,e⟩ := ih empty nd.2 (i-w x)
      exact ⟨r,List.mem_cons_of_mem x h,j,by rw [e,behind (x := x) h (fun eq => nd.1 (eq ▸ h))]⟩

theorem trace (t : Table) (n : Nat) (q : State) (i : Nat) :
    ∃ r ∈ edges n q, ∃ j, (traverse t (n+1) q i).2 =
      probes r (edges n q) + (traverse t n r j).2 := by
  obtain ⟨r,h,j,e⟩ := path (t n) (List.length_pos_iff.mp (branch n q).1) (unique ..) i
  exact ⟨r,h,j,by rw [traverse,e]⟩

/-- Even failed rank attempts follow the weight-load path of some
    possible source. The source need not represent the attempted rank. -/
theorem simulation (t : Table) (n : Nat) (q : State) (i : Nat) :
    ∃ xs : Bytes, xs.length = n ∧ (traverse t n q i).2 = (costs n q xs).2 := by
  induction n generalizing q i with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨r,mem,j,eq⟩ := trace t n q i
    obtain ⟨xs,len,price⟩ := ih r j
    refine ⟨pick n q r :: xs,by simp [len],?_⟩
    simp only [costs,pick_eq mem,←price,eq]

end Ordinal

end RCompress.Brotli.Snapshots
