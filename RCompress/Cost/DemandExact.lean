import RCompress.Cost.DemandVolume

namespace RCompress.LZ.Demand.Chain

variable {p : Limits} {d l m : Nat} {h : Bytes}

theorem inhabited (range : Range p d l) (pos : 0 < d) (fit : d ≤ h.length) (m : Nat) :
    ∃ out, Expands p h (copies d l m) out ∧ out.length = m*l := by
  induction m generalizing h with
  | zero => exact ⟨[],.nil _,by simp⟩
  | succ m ih =>
    have ok : Step p h (.copy d l) (periodic h d l) :=
      ⟨range,periodic_length,periodic_spec pos fit⟩
    obtain ⟨_,rest,len⟩ := ih (h := h++periodic h d l) (by rw [List.length_append];omega)
    rw [copies,List.replicate_succ]
    exact ⟨_,.cons ok rest,by rw [List.length_append,periodic_length,len,Nat.succ_mul,Nat.add_comm]⟩

theorem generated (range : Range p (l+1) l) (fit : l+1 ≤ h.length) {cap : Nat}
    (small : cap < l+1) (m : Nat) :
    ∃ s, prepare p cap h.length (m*l) (copies (l+1) l m) = some (h.length+m*l,s) ∧
      s.plan.length = volume l m := by
  obtain ⟨out,valid,len⟩ := inhabited range (Nat.zero_lt_succ l) fit m
  have hit := finishes valid (Nat.le_of_eq len) cap
  rw [len] at hit
  exact ⟨_,hit,count range.2.1 fit small (compact hit).2.2.2.2.2⟩

theorem deflate {cap : Nat} (small : cap ≤ 4) :
    ∃ s, prepare ⟨32768,3,258⟩ cap 259 133128 (copies 259 258 516) =
        some (133387,s) ∧ s.plan.length = 99975 := by
  have h := generated (h := List.replicate 259 0) (p := ⟨32768,3,258⟩) (l := 258)
    (by decide) (by rw [List.length_replicate];decide) (cap := cap) (by omega) 516
  simp only [List.length_replicate,show 516*258=133128 by decide,
    show 259+133128=133387 by decide,sharp] at h
  exact h

end RCompress.LZ.Demand.Chain
