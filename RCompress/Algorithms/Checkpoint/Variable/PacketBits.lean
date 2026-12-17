import RCompress.Algorithms.Checkpoint.Variable.PacketShape

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def encode (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) : Wire.Bits :=
  let z := save p r k ts h
  let bs := Wire.unpack z.body
  if marker p r k ts then z.tagged::bs else bs

def parse (tag : Bool) (bs : Wire.Bits) : Packet :=
  if tag then ⟨bs.headD false,Wire.pack bs.tail⟩ else ⟨false,Wire.pack bs⟩

def read (p : Limits) (r k : Nat) (ts : List Token) (bs : Wire.Bits) :=
  if bs.length = allBits p r k ts then
    some (deliver p r k ts (parse (marker p r k ts) bs))
  else none

theorem sizeEq (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    (encode p r k ts h).length = allBits p r k ts := by
  rw [← exactCost p r k ts h]
  unfold encode
  dsimp only
  split <;> simp

theorem unpackEq (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    parse (marker p r k ts) (encode p r k ts h) = save p r k ts h := by
  cases flag : marker p r k ts with
  | false =>
    have no := erased _ _ _ _ h flag
    simp [encode,parse,flag,Wire.pack_unpack]
    rw [← no]
  | true => simp [encode,parse,flag,Wire.pack_unpack]

theorem readEq (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    read p r k ts (encode p r k ts h) = some (stream p r h k ts) := by
  rw [read,sizeEq,ite_eq_left rfl,unpackEq,saveEq]

theorem lowerBits (p : Limits) (r k : Nat) (ts : List Token) (n : Nat)
    (enc : Bytes → Wire.Bits)
    (dec : Wire.Bits → Except Fault (Bytes × State))
    (size : ∀ h, (enc h).length = n)
    (lossless : ∀ h, dec (enc h) = stream p r h k ts) :
    allBits p r k ts ≤ n := by
  apply (least ..).mp
  refine ⟨fun h => Wire.value (enc h),fun i => dec (Wire.low n i),?_⟩
  intro h
  dsimp only
  rw [← size h,Wire.low_value,lossless]
  exact ⟨Wire.value_bound _,rfl⟩

end RCompress.LZ.Checkpoint.Variable
