import RCompress.Algorithms.FooterProbe

namespace RCompress.Container.Footer
open Wire

variable {f : Footer} {c : Chunk} {wire xs : Bytes} {n : Nat}

theorem full_width (chunk : Chunk.Word c wire) (kind : c.value = .footer f)
    (len : wire.length = 28) : ∃ r : Bytes, r.length = 27 ∧ wire = 147::r := by
  have range := limits chunk kind
  have cap := Varint.bound chunk.1
  have width := chunk.length
  rw [Chunk.size] at width
  have large : c.payloadSize = 19 := by omega
  have digits_len : c.lengthField.length = 9 := by omega
  obtain ⟨digits,body,_,_,rfl⟩ := chunk
  rcases (Varint.Tiny.types (by omega : c.payloadSize < 128)).mp digits.1 with short|⟨j,long⟩
  · rw [short,List.length_singleton] at digits_len
    omega
  · rw [long,large] at len ⊢
    rw [List.cons_append,List.length_cons] at len
    exact ⟨_,Nat.succ.inj len,rfl⟩

def inferEnd (a : Array UInt8) := backward (peek a 27++[147])

theorem promised {a : Array UInt8} (ok : Suffix f n a.toList) :
    inferEnd a = some (f,n) := by
  obtain ⟨pre,bs,c,eq,chunk,kind,rfl⟩ := ok
  have le := (limits chunk kind).2.2.2
  rw [inferEnd,samples,eq,List.reverse_append]
  by_cases short : bs.length ≤ 27
  · rw [List.take_append,List.take_of_length_le (by simpa using short : bs.reverse.length ≤ 27),
      List.append_assoc]
    have ok : Suffix f bs.length bs := ⟨[],bs,c,rfl,chunk,kind,rfl⟩
    let more := pre.reverse.take (27-bs.reverse.length)++[147]
    have seen := exact.mpr (prepend ok more.reverse)
    rwa [List.reverse_append,List.reverse_reverse] at seen
  · obtain ⟨r,len,rfl⟩ := full_width chunk kind (by omega)
    have ok : Suffix f (147::r).length (147::r) := ⟨[],_,c,rfl,chunk,kind,rfl⟩
    rw [List.reverse_cons,List.append_assoc,← show r.reverse.length = 27 by simp [len],
      List.take_left,← List.reverse_cons]
    exact exact.mpr ok

end RCompress.Container.Footer
