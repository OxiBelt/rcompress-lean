import RCompress.Algorithms.Checkpoint.Variable.PacketStability
import RCompress.Algorithms.Checkpoint.Variable.PacketBits

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def witness (p : Limits) (r k : Nat) (ts : List Token) (bs : Wire.Bits) :=
  candidate p r k ts (parse (marker p r k ts) bs)

def verify (p : Limits) (r k : Nat) (ts : List Token) (bs : Wire.Bits) :=
  if bs.length = allBits p r k ts then
    let h := witness p r k ts bs
    if encode p r k ts h = bs then some (stream p r h k ts) else none
  else none

theorem normalized (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    save p r k ts (witness p r k ts (encode p r k ts h)) = save p r k ts h := by
  rw [witness,unpackEq,stable]

theorem acceptsImage (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    verify p r k ts (encode p r k ts h) = some (stream p r h k ts) := by
  have same := normalized p r k ts h
  have codeEq : encode p r k ts (witness p r k ts (encode p r k ts h)) =
      encode p r k ts h := by
    rw [encode,same];rfl
  rw [verify,sizeEq,ite_eq_left rfl]
  dsimp only
  rw [ite_eq_left codeEq,← saveEq p r k ts (witness ..),same,saveEq]

theorem image {p : Limits} {r k : Nat} {ts : List Token} {bs : Wire.Bits}
    {res : Except Fault (Bytes × State)} :
    verify p r k ts bs = some res ↔
      ∃ h, encode p r k ts h = bs ∧ stream p r h k ts = res := by
  constructor
  · rw [verify];split
    · dsimp only;split
      next same => intro eq;exact ⟨_,same,Option.some.inj eq⟩
      next => simp
    · simp
  · rintro ⟨h,rfl,rfl⟩
    exact acceptsImage ..

end RCompress.LZ.Checkpoint.Variable
