import RCompress.Formats.Brotli.Scalars.ScalarLead

namespace RCompress.Brotli.Scalars

/-- Bits outside the variable scalar payload, including both
    arbitrary high bits of each follower. -/
inductive Fixed where
  | passthrough (raw : Bytes)
  | seven
  | eleven (b : Nat)
  | sixteen (b c : Nat)
  | twentyOne (b c d : Nat)
  deriving Repr, DecidableEq, BEq

def Fixed.modulus : Fixed → Nat
  | .passthrough _ => 1
  | .seven => 128
  | .eleven .. => 2048
  | .sixteen .. => 65536
  | .twentyOne .. => 2097152

structure Image where
  shape : Fixed
  value : Nat
  deriving Repr, DecidableEq, BEq

def image (part : Bytes) : Image :=
  match part with
  | [x] => if lead x = .one then ⟨.seven,x.toNat⟩ else ⟨.passthrough part,0⟩
  | [x,y] => if lead x = .two then
      ⟨.eleven (y.toNat/64),64*(x.toNat%32)+y.toNat%64⟩
    else ⟨.passthrough part,0⟩
  | [x,y,z] => if lead x = .three then
      ⟨.sixteen (y.toNat/64) (z.toNat/64),64*(64*(x.toNat%16)+y.toNat%64)+z.toNat%64⟩
    else ⟨.passthrough part,0⟩
  | [x,y,z,w] => if lead x = .four then
      ⟨.twentyOne (y.toNat/64) (z.toNat/64) (w.toNat/64),
       64*(64*(64*(x.toNat%8)+y.toNat%64)+z.toNat%64)+w.toNat%64⟩
    else ⟨.passthrough part,0⟩
  | _ => ⟨.passthrough part,0⟩

def modulus (xs : Bytes) := (image xs).shape.modulus

theorem options (xs : Bytes) :
    modulus xs ∈ ([1,128,2048,65536,2097152] : List Nat) := by
  rw [modulus]
  cases (image xs).shape <;> simp [Fixed.modulus]

theorem digitRange (xs : Bytes) : (image xs).value < modulus xs := by
  unfold modulus image
  split
  next x =>
    split
    next hit => exact (classifies x).1.mp hit
    next => exact Nat.zero_lt_one
  all_goals first | exact Nat.zero_lt_one | split <;> simp only [Fixed.modulus] <;> omega

end RCompress.Brotli.Scalars
