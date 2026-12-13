import RCompress.Core.SliceSink
import RCompress.Prefix.ByteNumerals

namespace RCompress.Wire.Descending

/-- Width and numeral are independent. Width can exceed eight even
    though the numerical field fits in an eight-bit register. -/
structure Code where
  data : BitVec 8
  size : BitVec 4
  deriving Repr, BEq

def narrow (r : Reservoir) : Code := ⟨BitVec.ofNat 8 r.data,BitVec.ofNat 4 r.size⟩

def keepLow (v : BitVec 8) (k : Nat) :=
  if k < 8 then v % ((1 : BitVec 8) <<< k) else v

theorem kept (v : BitVec 8) (k : Nat) : (keepLow v k).toNat = v.toNat % 2^k := by
  rw [keepLow];split
  next small =>
    have cap : 2^k < 2^8 := Nat.pow_lt_pow_right (by decide) small
    rw [BitVec.toNat_umod,BitVec.toNat_shiftLeft,show (1 : BitVec 8).toNat = 1 from rfl,
        Nat.one_shiftLeft,Nat.mod_eq_of_lt cap]
  next big =>
    have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt big)
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt cap)).symm

/-- The shifts below have BitVec semantics. A shift by eight or more
    clears an eight-bit lane. -/
def packed (s : Descending) (r : Code) : Descending :=
  let x := r.data
  let y := BitVec.ofNat 8 s.rest.data
  let w := r.size.toNat
  let n := w+s.rest.size
  if n < 8 then ⟨⟨(x+(y <<< w)).toNat,n⟩,s.output⟩
  else
    let k := n-8
    let byte := (x >>> k) + (y <<< (8-s.rest.size))
    drain ⟨⟨(keepLow x k).toNat,k⟩,UInt8.ofNat byte.toNat :: s.output⟩

variable {s : Descending} {r : Reservoir}

theorem packed_eq (ok : s.Ready) (fit : r.Valid) (depth : r.size ≤ 11)
    (byte : r.data < 256) : s.packed (narrow r) = s.prepend r := by
  have rem : s.rest.data < 2^8 := Nat.lt_of_lt_of_le ok.1
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt ok.2))
  have num : (narrow r).data.toNat = r.data := Nat.mod_eq_of_lt byte
  have sz : (narrow r).size.toNat = r.size := Nat.mod_eq_of_lt (by omega : r.size < 2^4)
  have high : (BitVec.ofNat 8 s.rest.data).toNat = s.rest.data := Nat.mod_eq_of_lt rem
  rw [← sliced_eq ok,packed,sliced]
  dsimp only
  rw [sz]
  split
  next short =>
    have cap : (r.join s.rest).data < 2^8 := Nat.lt_of_lt_of_le
      (Reservoir.join_valid fit ok.1) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt short))
    simp only [Reservoir.join] at cap
    rw [BitVec.toNat_add,num,BitVec.toNat_shiftLeft,high,Nat.shiftLeft_eq,
      Nat.add_mod_mod,Nat.mul_comm s.rest.data,Nat.mod_eq_of_lt cap]
    rfl
  next full =>
    have cap : s.highByte r < 2^8 := (clipped ok fit depth (by omega)).2.1
    unfold highByte lowerWidth at cap
    rw [kept,num,BitVec.toNat_add,BitVec.toNat_ushiftRight,num,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft,high,Nat.shiftLeft_eq,Nat.add_mod_mod,Nat.mul_comm s.rest.data,
      Nat.mod_eq_of_lt cap]
    rfl

end RCompress.Wire.Descending
