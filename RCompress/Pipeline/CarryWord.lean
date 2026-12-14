import RCompress.Cost.DrainOptimal

namespace RCompress.Wire

/-- Hold an unfinished field across input list boundaries. Count every
    full 64-bit insertion before the final flush. -/
structure Carry where
  buffer : Array UInt8 := #[]
  partialBits : Bits := []
  full : Nat := 0

namespace Carry

def bits (s : Carry) := unpack s.buffer.toList ++ s.partialBits

def state (s : Carry) : Writer := ⟨s.buffer,⟨0,0⟩⟩

def Valid (s : Carry) := s.partialBits.length < 64 ∧ s.buffer.size = 8*s.full

def put (s : Carry) (bs : Bits) := Writer.push 64 s.state (Reservoir.ofBits bs)

def flush (s : Carry) (bs : Bits) : Carry :=
  match s with
  | ⟨buf,_,n⟩ =>
    let start : Writer := ⟨buf,⟨0,0⟩⟩
    let writer := Writer.push 64 start (Reservoir.ofBits bs)
    ⟨writer.drain.buffer,[],n+1⟩

theorem flush_eq (s : Carry) (bs : Bits) :
    s.flush bs = ⟨(s.put bs).drain.buffer,[],s.full+1⟩ := by cases s;rfl

def push (s : Carry) (bs : Bits) : Carry :=
  let k := 64-s.partialBits.length
  let picked := bs.take k
  let front := s.partialBits++picked
  if 0 < k ∧ picked.length = k then (s.flush front).push (bs.drop k)
  else {s with partialBits := front}
termination_by bs.length
decreasing_by
  simp only [picked,k,List.length_take] at *
  rw [List.length_drop];omega

variable {s : Carry} {bs : Bits}

theorem put_eq (s : Carry) {bs : Bits} (safe : bs.length ≤ 64) :
    s.put bs = ⟨s.buffer,Reservoir.ofBits bs⟩ := by
  have h : s.state.pending.size+(Reservoir.ofBits bs).size ≤ 64 := by
    simpa [state,Reservoir.ofBits]
  rw [put,Writer.push,ite_eq_left h]
  simp [Writer.insert,state,Reservoir.join]

theorem filled (valid : s.Valid) (len : bs.length = 64) :
    (s.flush bs).Valid ∧ (s.flush bs).bits = unpack s.buffer.toList ++ bs := by
  let w := Writer.mk s.buffer (Reservoir.ofBits bs)
  have ok : w.Valid := Reservoir.ofBits_valid bs
  obtain ⟨_,eq,zero,n⟩ := Writer.drained ok
  have z : w.drain.pending.size = 0 := zero.trans (by simp [Writer.phase,w,Reservoir.ofBits,len])
  have size : w.drain.buffer.size = 8*(s.full+1) := by
    rw [n];simp [w,Reservoir.ofBits,len,valid.2,Nat.mul_succ]
  rw [flush_eq,put_eq _ (by omega)]
  refine ⟨⟨by change 0 < 64;decide,size⟩,?_⟩
  simp only [Writer.bits,z,Reservoir.bits,show low 0 w.drain.pending.data = [] from rfl,
    List.append_nil] at eq
  simpa [bits,w,Reservoir.bits,Reservoir.ofBits,low_value] using eq

theorem pushed {s : Carry} (valid : s.Valid) (xs : Bits) :
    (s.push xs).Valid ∧ (s.push xs).bits = s.bits ++ xs := by
  have lt := valid.1
  have len := List.length_take (i := 64-s.partialBits.length) (l := xs)
  rw [push]
  split
  next enough =>
    have le : (s.partialBits ++ xs.take (64-s.partialBits.length)).length = 64 := by
      rw [List.length_append];omega
    obtain ⟨v,e⟩ := filled valid le
    obtain ⟨good,same⟩ := pushed v (xs.drop (64-s.partialBits.length))
    refine ⟨good,?_⟩
    rw [same,e,List.append_assoc,List.append_assoc,List.take_append_drop,bits,List.append_assoc]
  next short =>
    have le : xs.length < 64-s.partialBits.length := by omega
    rw [List.take_of_length_le (Nat.le_of_lt le)]
    exact ⟨⟨by simp only [List.length_append];omega,valid.2⟩,(List.append_assoc ..).symm⟩
termination_by xs.length
decreasing_by rw [List.length_drop];omega

end Carry
end RCompress.Wire
