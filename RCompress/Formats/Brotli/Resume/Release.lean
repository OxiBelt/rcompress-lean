import RCompress.Formats.Brotli.Resume.Normal

namespace RCompress.Brotli.Resume.Cursor
open Wire

/-- Output bytes [sent, sent+count). Only copy the newly requested
    portion of committed history. A previous request may itself lie
    beyond the checkpoint, within a pending literal insertion. -/
def release (c : Cursor) (sent count : Nat) : Option Bytes := do
  let target := sent+count
  if target ≤ c.stage.produced then
    return (c.stage.buffer.extract sent target).toList
  else
    let extra ← peek c.phase (target-c.stage.produced) c.stage c.suffix
    return (c.stage.buffer.extract sent c.stage.produced).toList ++
      extra.drop (sent-c.stage.produced)

def Portion (c : Cursor) (sent count : Nat) (out : Bytes) :=
  ∃ visible, c.Offered (sent+count) visible ∧ out = visible.drop sent

variable {c : Cursor} {sent count limit : Nat} {out input finalBytes : Bytes}

theorem slice (c : Cursor) (start finish : Nat) :
    (c.stage.buffer.extract start finish).toList =
      (c.stage.buffer.toList.take finish).drop start := by
  rw [Array.toList_extract,List.extract_eq_take_drop,List.drop_take]

theorem extra_eq (c : Cursor) (sent : Nat) (xs : Bytes) :
    (c.stage.buffer.extract sent c.stage.produced).toList ++
    xs.drop (sent-c.stage.produced) = (c.stage.buffer.toList ++ xs).drop sent := by
  rw [slice,← c.stage.size,List.drop_append,Array.length_toList,
    List.take_of_length_le (by simp)]

theorem release_iff : c.release sent count = some out ↔ c.Portion sent count out := by
  constructor
  · intro h
    rw [release] at h
    split at h
    next inside =>
      cases h
      exact ⟨_,.inl ⟨inside,rfl⟩,slice ..⟩
    next more =>
      obtain ⟨_,raw,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      exact ⟨_,.inr ⟨by omega,_,peek_iff.mp raw,rfl⟩,extra_eq ..⟩
  · rintro ⟨visible,⟨le,rfl⟩ | ⟨lt,more,early,rfl⟩,rfl⟩
    · simp only [release,le,↓reduceIte,Option.pure_def,slice]
    · simp only [release,Nat.not_le_of_gt lt,↓reduceIte,peek_iff.mpr early,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def,extra_eq]

theorem Portion.length (h : c.Portion sent count out) : out.length = count := by
  obtain ⟨_,ok,rfl⟩ := h
  rw [List.length_drop,ok.size.1,Nat.add_sub_cancel_left]

theorem Portion.demand (h : c.Portion sent count out) : sent+count ≤ c.stage.demand := by
  obtain ⟨_,ok,_⟩ := h
  exact ok.size.2

theorem Portion.slice (h : c.Portion sent count out) (safe : c.stage.demand ≤ limit)
    (finish : (c.feed limit input).finish = some finalBytes) :
    out = (finalBytes.drop sent).take count := by
  obtain ⟨_,ok,rfl⟩ := h
  rw [ok.agrees safe finish,List.drop_take,Nat.add_sub_cancel_left]

theorem remnant_empty (c : Cursor) (n : Nat) (ok : c.available n = true) :
    c.release n 0 = some [] := by
  obtain ⟨out,h⟩ := available_iff.mp ok
  exact release_iff.mpr ⟨out,h,(List.drop_eq_nil_of_le (Nat.le_of_eq h.size.1)).symm⟩

end RCompress.Brotli.Resume.Cursor
