import RCompress.Formats.Container.Codec

namespace RCompress.Container.Access
open Wire ByteGrammar

theorem source_width {s : Source} {tag : Nat} {bs : Bytes} (ok : (Source.parser tag).accepts s bs) :
    bs.length ≤ 33 := by
  unfold Source.parser at ok
  split at ok
  · obtain ⟨_,pos,rfl⟩ := bind_pure.mp ok
    have := Varint.bound pos;omega
  split at ok
  · obtain ⟨_,pos,rfl⟩ := bind_pure.mp ok
    have := Varint.bound pos;omega
  split at ok
  · obtain ⟨_,read,rfl⟩ := bind_pure.mp ok
    obtain ⟨len,rfl⟩ := digest_iff.mp read
    rw [List.length_cons,len];decide
  · contradiction

theorem reference_width {r : Ref} {bs : Bytes}
    (ok : Ref.parser.accepts r bs) : bs.length ≤ 34 := by
  obtain ⟨f,_,_,⟨_,rfl⟩,sub,rfl⟩ := ok
  dsimp only at sub
  split at sub
  next =>
    obtain ⟨_,s,rfl⟩ := bind_pure.mp sub
    have := source_width s
    simp;omega
  next => contradiction

theorem batch_width {rs : List Ref} {bs : Bytes} (ok : references.accepts rs bs) :
    bs.length ≤ 545 := by
  obtain ⟨a,_,_,list,sub,rfl⟩ := ok
  dsimp only at sub
  split at sub
  next limit =>
    obtain ⟨rfl,rfl⟩ := sub
    obtain ⟨size,hi,_,seq,eq⟩ := counted_iff.mp list
    have cap {items : List Ref} {data : Bytes} (word : Sequence Ref.parser items data) :
        data.length ≤ 34*items.length := by
      induction word with
      | nil => exact Nat.zero_le _
      | cons head _ ih =>
        have := reference_width head
        rw [List.length_cons,List.length_append];omega
    have := cap seq
    rw [eq]
    simp;omega
  next => contradiction

theorem codec_width {c : Codec} {bs : Bytes} (ok : Codec.parser.accepts c bs) :
    bs.length ≤ 555 := by
  obtain ⟨tag,_,data,⟨_,rfl⟩,body,rfl⟩ := ok
  unfold Codec.body at body
  split at body
  · obtain ⟨rfl,rfl⟩ := body;simp
  split at body
  · obtain ⟨_,n,rfl⟩ := bind_pure.mp body
    have := Varint.bound n;simp;omega
  split at body
  · obtain ⟨_,n,rfl⟩ := bind_pure.mp body
    have := Varint.bound n;simp;omega
  split at body
  · obtain ⟨_,_,_,n,more,rfl⟩ := body
    obtain ⟨_,set,rfl⟩ := bind_pure.mp more
    have := Varint.bound n
    have := batch_width set
    simp;omega
  · contradiction

end RCompress.Container.Access
