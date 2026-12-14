import RCompress.Cost.AliasExtent

namespace RCompress.Deflate.Variant
open Wire LZ

theorem fixed_end {ts : List Token} {bs : Bits} (ok : Events fixedLL fixedD ts bs) :
    7 ≤ bs.length := by
  induction ok with
  | endCode stop =>
    rcases encoding.mp stop with ⟨_,rfl⟩|⟨_,eq,_⟩
    · decide +kernel
    · contradiction
  | next _ _ ih => rw [List.length_append];omega

theorem minimum_bits {rule : Dynamic.Rule} {pos : Nat} {last : Bool} {r : Record} {bs : Bits}
    (ok : Section rule pos last r bs) : 10 ≤ bs.length := by
  cases ok with
  | stored raw =>
    cases raw with
    | block _ len _ _ =>
      have := len.1
      simp only [List.length_cons,List.length_append];omega
  | fixed run =>
    have := fixed_end run
    simp only [List.length_cons];omega
  | coded hdr _ =>
    cases hdr with
    | trees description _ _ _ _ =>
      obtain ⟨_,rfl⟩ := Dynamic.meta_encoding.mp description
      simp only [List.length_append,List.length_cons,Dynamic.meta_size];omega

theorem two_bytes {rule : Dynamic.Rule} {rs : List Record} {xs : Bytes}
    (ok : Program rule rs xs) : 2 ≤ xs.length := by
  obtain ⟨bs,pad,script,_,eq⟩ := ok
  have len := congrArg List.length eq
  rw [unpack_length,List.length_append] at len
  cases script with
  | last head => have := minimum_bits head;omega
  | more head _ => have := minimum_bits head;rw [List.length_append] at len;omega

end RCompress.Deflate.Variant
