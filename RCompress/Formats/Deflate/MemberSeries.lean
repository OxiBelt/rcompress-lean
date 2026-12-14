import RCompress.Formats.Deflate.MemberEdges

namespace RCompress.Deflate.Collect
open Wire

structure Verified (f : Entry) (x raw : Bytes) : Prop where
  payload : f.Meaning x
  header : ∃ h : Gzip.Header, h.Valid ∧ raw = h.bytes ++ f.raw ++ Inspect.trailer f.info

inductive Series : List Entry → Bytes → Bytes → Prop where
  | empty : Series [] [] []
  | cons {f fs x y a b} : Verified f x a → Series fs y b →
      Series (f::fs) (x++y) (a++b)

variable {f : Entry} {fs : List Entry} {x y raw : Bytes}

theorem Verified.member (ok : Verified f x raw) : Gzip.Member x raw := by
  obtain ⟨h,good,rfl⟩ := ok.header
  rw [ok.payload.1]
  exact Inspect.emit good ok.payload.sound

theorem Verified.length (ok : Verified f x raw) : f.info.length = x.length := by
  rw [ok.payload.1];rfl

theorem Verified.size (ok : Verified f x raw) : f.raw.length + 18 ≤ raw.length := by
  obtain ⟨h,good,rfl⟩ := ok.header
  have len := Gzip.header_min h
  simp only [Inspect.trailer,List.length_append,little_length];omega

theorem recover (ok : Gzip.Member x raw) : ∃ f, Verified f x raw := by
  cases ok with
  | @data h head body crc size choice coded sum len =>
    obtain ⟨good,rfl⟩ := Gzip.header_shape.mp choice
    obtain ⟨_,rfl⟩ := leField_iff.mp sum
    obtain ⟨_,rfl⟩ := leField_iff.mp len
    obtain ⟨entry,rfl,safe⟩ := describe coded
    exact ⟨entry,safe,h,good,by simp [safe.1,Inspect.trailer,Inspect.data,Gzip.isize]⟩

theorem Series.input (ok : Series fs x raw) : Gzip.Many x raw := by
  induction ok with
  | empty => exact .nil
  | cons good _ ih => exact .cons good.member ih

theorem accepts (ok : Gzip.Many x raw) : ∃ fs, Series fs x raw := by
  induction ok with
  | nil => exact ⟨_,.empty⟩
  | cons good _ ih =>
    obtain ⟨_,first⟩ := recover good
    obtain ⟨_,later⟩ := ih
    exact ⟨_,.cons first later⟩

def bytes (fs : List Entry) := (fs.map (·.raw.length)).sum

theorem Series.cost (ok : Series fs x raw) : bytes fs + 18*fs.length ≤ raw.length := by
  induction ok with
  | empty => simp [bytes]
  | cons first _ ih =>
    have := first.size
    simp only [bytes,List.length_append,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem Series.nonempty (ok : Series fs x raw) (ne : raw ≠ []) : fs ≠ [] := by
  cases ok with
  | empty => contradiction
  | cons => simp

end RCompress.Deflate.Collect
