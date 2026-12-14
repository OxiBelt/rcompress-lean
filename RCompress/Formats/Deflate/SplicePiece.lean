import RCompress.Formats.Deflate.WirePath

namespace RCompress.Deflate.Splice
open Wire LZ

inductive Piece where
  | stored (gap : Bits) (bytes : Bytes)
  | fixed (data : Bits)
  | dynamic (data : Bits)
  deriving Repr, BEq

def adjust (n : Nat) (gap : Bits) :=
  gap.take n ++ List.replicate (n-gap.length) false

@[simp] theorem adjusted (n : Nat) (gap : Bits) : (adjust n gap).length = n := by
  simp only [adjust,List.length_append,List.length_replicate,List.length_take];omega

theorem stays {n : Nat} {gap : Bits} (ok : gap.length = n) : adjust n gap = gap := by
  rw [← ok,adjust,List.take_length,Nat.sub_self];simp

def Piece.bits (pos : Nat) (last : Bool) : Piece → Bits
  | .fixed data => last :: true :: false :: data
  | .dynamic data => last :: false :: true :: data
  | .stored gap xs => last :: false :: false ::
      (adjust (padding (pos+3)) gap ++ low 16 xs.length ++ low 16 (65535-xs.length) ++ unpack xs)

def Piece.origin (pos : Nat) : Piece → Prop
  | .stored gap _ => gap.length = padding (pos+3)
  | _ => True

inductive Spells (rule : Dynamic.Rule) : Piece → List Token → Prop
  | stored (gap : Bits) (xs : Bytes) : xs.length ≤ 65535 →
      Spells rule (.stored gap xs) (xs.map Token.lit)
  | fixed {ts bs} : BodySpec fixedLL fixedD ts bs → Spells rule (.fixed bs) ts
  | dynamic {book head ts bs} : Dynamic.HeaderSpec rule book head → BodySpec book.ll book.dd ts bs →
      Spells rule (.dynamic (head++bs)) ts

variable {rule : Dynamic.Rule} {a : Piece} {ts : List Token} {pos : Nat} {last : Bool} {bs : Bits}

theorem reopen (hit : Live.UnitBlock rule pos last ts bs) :
    ∃ a : Piece, Spells rule a ts ∧ a.origin pos ∧ bs = a.bits pos last := by
  cases hit with
  | fixed code => exact ⟨_,.fixed code,trivial,rfl⟩
  | dynamic h code => exact ⟨_,.dynamic h code,trivial,rfl⟩
  | @stored xs data raw =>
    cases raw with
    | @block gap n check inv len x y eq =>
      obtain ⟨_,rfl⟩ := field_iff.mp x
      obtain ⟨_,rfl⟩ := field_iff.mp y
      refine ⟨_,.stored gap xs (by omega),len,?_⟩
      rw [Piece.bits,stays len,show 65535-xs.length = inv by omega]

theorem write (ok : Spells rule a ts) (pos : Nat) (last : Bool) :
    Live.UnitBlock rule pos last ts (a.bits pos last) := by
  cases ok with
  | fixed code => exact .fixed code
  | dynamic head code => exact .dynamic head code
  | stored gap xs le =>
    exact .stored (.block (adjusted ..) (field_iff.mpr ⟨by omega,rfl⟩)
      (field_iff.mpr ⟨by omega,rfl⟩) (by omega))

end RCompress.Deflate.Splice
