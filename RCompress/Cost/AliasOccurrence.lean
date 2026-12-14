import RCompress.Formats.Deflate.AliasRead

namespace RCompress.Deflate.Variant
open Wire LZ

variable {ll dd : Alphabet} {d : Nat} {i : Item} {bs tail : Bits}

theorem rejects (ok : canUse ll dd d) (suffix : Bits) :
    readItem ll dd (other ll dd d++suffix) = none := by
  have hit := ok.2.2.1
  have denied (xs : Bits) :
      Band.parse lengths (284-257) (low 5 31++xs) = none :=
    (terminal xs).1
  simp only [other,List.append_assoc,readItem,ll.parse_word hit,Option.bind_eq_bind,
    Option.bind_some,show ¬ 284 < 256 by decide,show 284 ≠ 256 by decide,↓reduceIte,
    denied,Option.bind_none]

theorem recognized (ok : canUse ll dd d) (suffix : Bits) :
    read ll dd (other ll dd d++suffix) = some (some (.copy d 258),suffix) :=
  consume (encoding.mpr (Or.inr ⟨_,rfl,ok,rfl⟩)) _

theorem difference :
    read ll dd bs = some (i,tail) ∧ readItem ll dd bs = none ↔
      ∃ d, canUse ll dd d ∧ i = some (.copy d 258) ∧ bs = other ll dd d++tail := by
  constructor
  · rintro ⟨hit,miss⟩
    obtain ⟨_,ok,rfl⟩ := sound hit
    rcases encoding.mp ok with ⟨permit,rfl⟩|⟨_,rfl,extra,rfl⟩
    · rw [readItem_emit permit] at miss;contradiction
    · exact ⟨_,extra,rfl,rfl⟩
  · rintro ⟨_,extra,rfl,rfl⟩
    exact ⟨recognized extra _,rejects extra _⟩

theorem fixed (hd : 1 ≤ d) (hi : d ≤ 32768) : canUse fixedLL fixedD d := by
  refine ⟨hd,hi,by change 284 < 288;decide,?_⟩
  have lt := Band.find_lt distances_valid hd (by omega)
  change Band.find d offsets < 30 at lt
  change Band.find d offsets < 2^5
  omega

theorem fixed_penalty (d : Nat) :
    (other fixedLL fixedD d).length =
      (emit fixedLL fixedD (some (.copy d 258))).length+5 := by
  have counts : (fixedLL.word 284).length = 8 ∧
      (fixedLL.word (lengthSymbol 258)).length = 8 ∧
      (Band.tailBits lengths 258).length = 0 := by decide +kernel
  simp only [other,emit,List.length_append,low_length,counts.1,counts.2.1,counts.2.2];omega

end RCompress.Deflate.Variant
