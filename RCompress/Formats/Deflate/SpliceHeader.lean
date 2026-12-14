import RCompress.Cost.HeaderCeiling

namespace RCompress.Deflate.Splice
open Wire RCompress.Deflate.Dynamic

/-- Find the dynamic alphabet boundary without measuring the unread stream. -/
def extract (rule : Rule) (bs : Bits) : Option (Books × Bits × Bits) := do
  let span := bs.take 2297
  let (b,left) ← readHeader rule span
  let n := span.length - left.length
  return (b,bs.take n,bs.drop n)

variable {rule : Rule} {bs hdr rest : Bits} {b : Books}

theorem extracted : extract rule bs = some (b,hdr,rest) ↔
    HeaderSpec rule b hdr ∧ bs = hdr ++ rest := by
  constructor
  · intro got
    obtain ⟨⟨bb,left⟩,read,done⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨h,spec,eq⟩ := header_iff.mp read
    have n : (bs.take 2297).length - left.length = h.length := by
      rw [eq,List.length_append];omega
    have all := List.take_append_drop 2297 bs
    rw [eq,List.append_assoc] at all
    have same : bs.take h.length = h := by
      conv => lhs;rhs;rw [← all]
      exact List.take_left
    cases done
    rw [n]
    exact ⟨same.symm ▸ spec,(List.take_append_drop ..).symm⟩
  · rintro ⟨ok,rfl⟩
    have bound := Live.header_ceiling ok
    have eq : (hdr++rest).take 2297 = hdr++rest.take (2297-hdr.length) := by
      rw [List.take_append,List.take_of_length_le bound]
    have hit := (header_iff (bs := (hdr++rest).take 2297)
      (rest := rest.take (2297-hdr.length))).mpr ⟨_,ok,eq⟩
    simp only [extract,hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [eq,List.length_append,Nat.add_sub_cancel,List.take_left,List.drop_left]

end RCompress.Deflate.Splice
