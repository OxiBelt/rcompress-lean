import RCompress.Core.Reservoir
import RCompress.Spec.LZ

namespace RCompress.Wire

def Reservoir.discardByte (r : Reservoir) : Reservoir := ⟨r.data/256,r.size-8⟩

theorem Reservoir.peel {r : Reservoir} (ok : r.Valid) (full : 8 ≤ r.size) :
    r.discardByte.Valid ∧ r.bits = octet (UInt8.ofNat r.data) ++ r.discardByte.bits := by
  have pull : r.pull 8 = some (r.data % 256,r.discardByte) := by
    rw [pull,ite_eq_left full]
    rfl
  have valid := (pull_valid ok pull).1
  have first : ofBits (octet (UInt8.ofNat r.data)) = ⟨r.data%256,8⟩ := by
    simp [ofBits,UInt8.toNat_ofNat']
  have same : (ofBits (octet (UInt8.ofNat r.data))).join r.discardByte = r := by
    rw [first]
    cases r with
    | mk v w =>
      change Reservoir.mk (v%256+256*(v/256)) (8+(w-8)) = ⟨v,w⟩
      rw [Nat.mod_add_div,Nat.add_sub_of_le full]
  exact ⟨valid,by simpa [same] using join_bits (ofBits_valid (octet (UInt8.ofNat r.data))) valid⟩

structure Writer where
  buffer : Array UInt8 := #[]
  pending : Reservoir := ⟨0,0⟩
  deriving Repr, BEq

namespace Writer

def Valid (s : Writer) := s.pending.Valid

def bits (s : Writer) := unpack s.buffer.toList ++ s.pending.bits

def phase (s : Writer) := s.pending.size%8

def dropByte (s : Writer) : Writer :=
  ⟨s.buffer.push (UInt8.ofNat s.pending.data),s.pending.discardByte⟩

def drain (s : Writer) : Writer :=
  if s.pending.size < 8 then s else drain s.dropByte
termination_by s.pending.size
decreasing_by simp [dropByte,Reservoir.discardByte];omega

variable {s : Writer} {r : Reservoir} {w : Nat}

theorem initial : Valid {} := by change 0 < 2^0;decide

theorem length (s : Writer) : s.bits.length = 8*s.buffer.size + s.pending.size := by
  simp [bits,Reservoir.bits]

theorem invariant (s : Writer) : s.bits.length%8 = s.phase := by rw [length,phase];omega

theorem dropped (ok : s.Valid) (full : 8 ≤ s.pending.size) :
    s.dropByte.Valid ∧ s.dropByte.bits = s.bits := by
  have h := Reservoir.peel ok full
  refine ⟨h.1,?_⟩
  rw [bits,bits,h.2]
  simp only [dropByte,Array.toList_push,unpack_append,unpack_cons,unpack_nil,
    List.append_nil,List.append_assoc]

theorem drained {s : Writer} (ok : s.Valid) : s.drain.Valid ∧ s.drain.bits = s.bits ∧
    s.drain.pending.size = s.phase ∧ s.drain.buffer.size = s.buffer.size + s.pending.size/8 := by
  rw [drain]
  split
  next short => exact ⟨ok,rfl,(Nat.mod_eq_of_lt short).symm,by rw [Nat.div_eq_of_lt short];rfl⟩
  next full =>
    obtain ⟨valid,same⟩ := dropped ok (by omega)
    obtain ⟨v,word,bound,len⟩ := drained valid
    refine ⟨v,word.trans same,?_,?_⟩
    · rw [bound,← invariant,same,invariant]
    · rw [len]
      simp only [dropByte,Array.size_push,Reservoir.discardByte]
      omega
termination_by s.pending.size
decreasing_by simp [dropByte,Reservoir.discardByte];omega

def insert (s : Writer) (field : Reservoir) : Writer :=
  ⟨s.buffer,s.pending.join field⟩

theorem inserted (ok : s.Valid) (fit : r.Valid) :
    (s.insert r).Valid ∧ (s.insert r).bits = s.bits ++ r.bits := by
  refine ⟨Reservoir.join_valid ok fit,?_⟩
  simp only [insert,bits,Reservoir.join_bits ok fit,List.append_assoc]

def push (capacity : Nat) (s : Writer) (field : Reservoir) :=
  if s.pending.size+field.size ≤ capacity then s.insert field else s.drain.insert field

theorem push_ok (ok : s.Valid) (fit : r.Valid) :
    (push w s r).Valid ∧ (push w s r).bits = s.bits ++ r.bits := by
  rw [push]
  split
  · exact inserted ok fit
  · have h := drained ok
    simpa only [h.2.1] using inserted h.1 fit

theorem push_size (ok : s.Valid) (space : r.size + 7 ≤ w) : (push w s r).pending.size ≤ w := by
  rw [push]
  split
  · assumption
  · change s.drain.pending.size + r.size ≤ w
    rw [(drained ok).2.2.1,phase];omega

theorem push_width (ok : s.Valid) (fit : r.Valid) (space : r.size + 7 ≤ w) :
    (push w s r).pending.data < 2^w :=
  Nat.lt_of_lt_of_le (push_ok ok fit).1
    (Nat.pow_le_pow_right (by decide : 0 < 2) (push_size ok space))

theorem push_phase (ok : s.Valid) (fit : r.Valid) :
    (push w s r).phase = (s.phase+r.size)%8 := by
  rw [← invariant,(push_ok ok fit).2,List.length_append]
  simp only [Reservoir.bits,low_length,← invariant]
  omega

def finish (s : Writer) : Bytes :=
  let out := s.drain
  if out.pending.size = 0 then out.buffer.toList
  else (out.buffer.push (UInt8.ofNat out.pending.data)).toList

theorem short_pack (ok : r.Valid) (short : r.size < 8) :
    pack r.bits = if r.size = 0 then [] else [UInt8.ofNat r.data] := by
  split
  next zero => simp [Reservoir.bits,zero,show low 0 r.data = [] from rfl,pack,align,padding,groups]
  next nonzero =>
    apply unpack_injective
    rw [unpack_pack,unpack_cons,unpack_nil,List.append_nil]
    have len : (align r.bits).length = 8 := by
      simp only [align,padding,List.length_append,List.length_replicate,Reservoir.bits,low_length]
      omega
    have zeros (n : Nat) : value (List.replicate n false) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,value,ih]
    have val : value (align r.bits) = r.data := by
      rw [align,value_append,zeros,Nat.mul_zero,Nat.add_zero,Reservoir.bits,value_low ok]
    simpa only [val] using (octet_inverse len).symm

theorem finish_eq (ok : s.Valid) : s.finish = pack s.bits := by
  obtain ⟨v,e,r,_⟩ := drained ok
  rw [finish,← e,bits,pack_append,short_pack v (by rw [r,phase];omega)]
  split <;> simp

end Writer
end RCompress.Wire
