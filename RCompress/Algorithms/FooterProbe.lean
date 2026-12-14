import RCompress.Formats.Container.FooterRead

namespace RCompress.Container.Footer

variable {f : Footer} {n : Nat} {xs : Bytes}

theorem prepend (ok : Suffix f n xs) (before : Bytes) : Suffix f n (before++xs) := by
  obtain ⟨a,b,c,rfl,word,kind,len⟩ := ok
  exact ⟨before++a,b,c,(List.append_assoc ..).symm,word,kind,len⟩

theorem bounded :
    Suffix f n (xs.drop (xs.length-28)) ↔ Suffix f n xs := by
  constructor
  · intro ok
    have eq := prepend ok (xs.take (xs.length-28))
    rwa [List.take_append_drop] at eq
  · rintro ⟨a,b,c,rfl,word,kind,len⟩
    have max := (limits word kind).2.2.2
    have le : (a++b).length-28 ≤ a.length := by rw [List.length_append];omega
    exact ⟨_,b,c,List.drop_append_of_le_length le,word,kind,len⟩

def peek (a : Array UInt8) (limit : Nat) :=
  (a.extract (a.size-limit) a.size).toList.reverse

theorem samples (a : Array UInt8) (limit : Nat) :
    peek a limit = (a.toList.reverse.take limit) := by
  rw [peek,Array.toList_extract,List.extract_eq_take_drop,List.take_reverse,Array.length_toList]
  rw [List.take_of_length_le (by simp)]

def locateEnd (a : Array UInt8) := backward (peek a 28)

theorem indexed {a : Array UInt8} :
    locateEnd a = some (f,n) ↔ Suffix f n a.toList := by
  rw [locateEnd,samples,List.take_reverse,exact,bounded]

theorem cap (a : Array UInt8) (limit : Nat) : (peek a limit).length ≤ limit := by
  rw [samples,List.length_take];omega

end RCompress.Container.Footer
