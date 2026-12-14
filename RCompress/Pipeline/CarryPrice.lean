import RCompress.Pipeline.CarryWord

namespace RCompress.Wire.Carry

def finish (s : Carry) : Bytes × Nat :=
  if s.partialBits.isEmpty then (s.buffer.toList,s.full)
  else ((s.put s.partialBits).finish,s.full+1)

theorem first : Valid {} := by exact ⟨by decide,rfl⟩

theorem finished {s : Carry} (v : s.Valid) :
    s.finish = (pack s.bits,Writer.loads 0 s.bits.length) := by
  have eq : s.bits.length = 64*s.full+s.partialBits.length := by
    rw [bits,List.length_append,unpack_length,Array.length_toList,v.2];omega
  rw [finish,eq]
  split
  next empty =>
    have h : s.partialBits = [] := by simpa using empty
    have same : pack s.bits = s.buffer.toList := by
      rw [bits,h,List.append_nil,pack,align_already (by rw [unpack_length];omega),groups_unpack]
    rw [same,h,Prod.mk.injEq]
    refine ⟨rfl,?_⟩
    rw [List.length_nil,Writer.loads];split <;> omega
  next h =>
    have pos := List.length_pos_iff.mpr (show s.partialBits ≠ [] by simpa using h)
    have lt := v.1
    rw [put_eq _ (Nat.le_of_lt lt),Writer.finish_eq (by exact Reservoir.ofBits_valid _)]
    simp only [Writer.bits,Reservoir.bits_ofBits,bits,Prod.mk.injEq,true_and]
    unfold Writer.loads;split <;> omega

theorem compare {s : Carry} (v : s.Valid) :
    Writer.Schedule 0 s.bits.length s.finish.2 ∧
    ∀ m, Writer.Schedule 0 s.bits.length m → s.finish.2 ≤ m := by
  rw [finished v]
  exact ⟨Writer.feasible (by decide),fun _ ok => Writer.lower ok⟩

end RCompress.Wire.Carry
