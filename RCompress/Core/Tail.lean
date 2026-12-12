import RCompress.Core.Bytes

namespace RCompress.Wire

/-- Skip any unread high bits in the current byte. Given a suffix of a
    complete byte stream, its length modulo eight gives that skip count. -/
def byteTail (rest : Bits) : Bytes := groups (rest.drop (rest.length % 8))

theorem byteTail_spec (rest : Bits) :
    ∃ pad, pad.length < 8 ∧ rest = pad ++ unpack (byteTail rest) := by
  refine ⟨rest.take (rest.length % 8), ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [byteTail,unpack_groups _ (by rw [List.length_drop]; omega),List.take_append_drop]

theorem byteTail_append {pad : Bits} (len : pad.length < 8) (xs : Bytes) :
    byteTail (pad ++ unpack xs) = xs := by
  have eq : (pad ++ unpack xs).length % 8 = pad.length := by
    rw [List.length_append,unpack_length]
    omega
  rw [byteTail,eq,List.drop_left,groups_unpack]

theorem split_at_boundary {xs : Bytes} {a b : Bits} (eq : unpack xs = a ++ b)
    (aligned : b.length % 8 = 0) :
    xs = pack a ++ groups b := by
  have len := congrArg List.length eq
  rw [unpack_length,List.length_append] at len
  apply unpack_injective
  rw [eq,unpack_append,unpack_pack,unpack_groups b aligned,align_already (by omega)]

theorem unpack_pack_append (bs : Bits) (xs : Bytes) :
    unpack (pack bs ++ xs) = bs ++ (List.replicate (padding bs.length) false ++ unpack xs) := by
  rw [unpack_append,unpack_pack,align,List.append_assoc]

end RCompress.Wire
