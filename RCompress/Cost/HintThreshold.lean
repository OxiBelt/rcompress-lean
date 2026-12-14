import RCompress.Algorithms.HintGuard
import RCompress.Cost.DirectoryThreshold

namespace RCompress.Container.Access

variable {p : Profile} {a : Array UInt8} {fr : Frame} {ptr : Nat}

theorem same_price (wire : fr.WireWord a.toList)
    (valid : DirectoryAt fr.entries ptr) (k : Nat) :
    preliminary k a ptr = enough k (seek a ptr) := by
  by_cases zero : ptr = 0
  · subst ptr;rfl
  have hit := directory wire valid
  rw [contents valid zero] at hit
  obtain ⟨s,hit1,parsed⟩ := (seek_iff zero).mp hit
  have recovered := rows_exact wire
  have all := (items_iff (bs := s.bytes)).mpr ⟨_,parsed,recovered⟩
  simp only [preliminary,hit1,Option.bind_some,check_valid all rfl,hit,enough,recovered]
  rw [show (ptr == 0) = false by simp [zero],Bool.false_or]
  split <;> simp_all

theorem quick_exact (ok : Structure p fr a.toList) (brief : Bool) (k : Nat) :
    quick p brief k a = allow p brief k a := by
  obtain ⟨wire,_,order⟩ := ok
  rw [quick,materialize,index,flag wire]
  split
  · rfl
  next physical =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    generalize (fr.entries.filterMap event).countP Event.starts = n at order
    generalize p.convention.footer fr.flags = bit at order ⊢
    cases order with
    | compact => rfl
    | @extended _ ptr pos foot _ dir entries last fit =>
      have atFoot : (pos,foot) ∈ fr.entries.filterMap Located.footer := by simp [entries]
      obtain ⟨suffixLength,suffix,_⟩ :=
        found wire (by simpa using physical : p.paddingAfterFooter = false) last atFoot
      have locate : endReader brief a = some (foot,suffixLength) := by
        cases brief
        · exact Footer.indexed.mpr suffix
        · exact Footer.promised suffix
      have size := fit.1
      rw [Array.length_toList] at size
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,locate,
        Option.bind_some,size,fit.2,same_price wire dir]

theorem threshold_eq {policy : Policy} {s : Brotli.Standard} {archive : Archive} {n k : Nat}
    (word : Encodes policy s a.toList archive n)
    (ok : Structure policy.profile fr a.toList) (physical : policy.profile.paddingAfterFooter = false)
    (present : (listed fr.entries).isSome = true) (brief : Bool) :
    quick policy.profile brief k a = true ↔ extract policy s k a.toList = some archive := by
  rw [quick_exact ok];exact sharp word ok physical present brief

end RCompress.Container.Access
