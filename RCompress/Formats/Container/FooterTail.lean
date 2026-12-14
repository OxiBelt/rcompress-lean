import RCompress.Formats.Container.Chunk

namespace RCompress.Container.Footer
open Wire

/-- Only the final physical chunk. No claim on the prefix,
    embedded size or directory target. -/
def Suffix (f : Footer) (n : Nat) (xs : Bytes) :=
  ∃ before wire c, xs = before++wire ∧ Chunk.Word c wire ∧
    c.value = .footer f ∧ wire.length = n

variable {f : Footer} {n : Nat} {xs wire : Bytes} {c : Chunk}

theorem split_tail (ok : Chunk.Word c wire) (kind : c.value = .footer f) :
    ∃ a b, Varint.field.accepts f.size a ∧ Varint.field.accepts f.directory b ∧
      c.payloadSize = 1+a.length+b.length ∧
      wire = c.lengthField++(10::(a.reverse++b.reverse)) := by
  obtain ⟨_,bs,item,len,rfl⟩ := ok
  rw [kind] at item
  cases item with
  | footer word =>
    obtain ⟨a,b,sz,ptr,rfl⟩ := word
    exact ⟨a,b,sz,ptr,by simp at len;omega,rfl⟩

theorem limits (ok : Chunk.Word c wire) (kind : c.value = .footer f) :
    3 ≤ c.payloadSize ∧ c.payloadSize ≤ 19 ∧ 4 ≤ wire.length ∧ wire.length ≤ 28 := by
  obtain ⟨a,b,size,ptr,len,_⟩ := split_tail ok kind
  have left := Varint.bound size
  have right := Varint.bound ptr
  have length := Varint.bound ok.1
  rw [ok.length,Chunk.size];omega

theorem Suffix.digits (ok : Suffix f n xs) :
    ∃ a b d r, Varint.field.accepts f.size a ∧ Varint.field.accepts f.directory b ∧
      Varint.field.accepts (1+a.length+b.length) d ∧
      n = d.length+(1+a.length+b.length) ∧
      xs.reverse = b++(a++10::(d.reverse++r)) := by
  obtain ⟨pre,wire,c,rfl,chunk,kind,rfl⟩ := ok
  obtain ⟨a,b,size,ptr,len,eq⟩ := split_tail chunk kind
  refine ⟨a,b,c.lengthField,pre.reverse,size,ptr,len ▸ chunk.1,?_,?_⟩
  · rw [chunk.length,Chunk.size,len]
  · simp [eq,List.append_assoc]

theorem from_digits {a b d r : Bytes}
    (size : Varint.field.accepts f.size a) (ptr : Varint.field.accepts f.directory b)
    (len : Varint.field.accepts (1+a.length+b.length) d)
    (eq : xs.reverse = b++(a++10::(d.reverse++r))) :
    Suffix f (d.length+(1+a.length+b.length)) xs := by
  let body := 10::(a.reverse++b.reverse)
  have count : body.length = 1+a.length+b.length := by simp [body];omega
  refine ⟨r.reverse,d++body,⟨d,_,.footer f⟩,?_,⟨len,body,.footer ⟨a,b,size,ptr,rfl⟩,count,rfl⟩,rfl,?_⟩
  · apply List.reverse_inj.mp
    simp [eq,body,List.append_assoc]
  · rw [List.length_append,count]

end RCompress.Container.Footer
