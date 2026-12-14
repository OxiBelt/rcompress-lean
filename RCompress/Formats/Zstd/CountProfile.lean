import RCompress.Formats.Zstd.Section

namespace RCompress.Zstd.Seq.Count
open Wire

/-- Keep the proposed decoded-zero interpretation explicit.
    This does not change the default series reader. -/
inductive Rule where
  | firstByte
  | numeric
  deriving BEq, DecidableEq, Repr

def Spells (p : Rule) (n : Nat) (bs : Bytes) :=
  Amount n bs ∨ (p = Rule.numeric ∧ n = 0 ∧ bs = [128,0])

def read (p : Rule) (xs : Bytes) :=
  match xs with
  | 128::0::tail => if p = Rule.numeric then some (0,tail) else none
  | _ => readAmount xs

variable {p : Rule} {n : Nat} {xs tail : Bytes}

theorem first (x : UInt8) (tail : Bytes) :
    readLittle 1 (x::tail) = some (x.toNat,tail) := by
  have f : LEField 1 x.toNat [x] := by simp [LEField,unpack_cons]
  exact readLittle_iff.mpr ⟨x.toNat_lt,by rw [← (leField_iff.mp f).2];rfl⟩

theorem excluded (tail : Bytes) : readAmount (128::0::tail) = none := by
  rw [readAmount,first]
  simp [first]

theorem relation :
    read p xs = some (n,tail) ↔
      readAmount xs = some (n,tail) ∨ (p = Rule.numeric ∧ n = 0 ∧ xs = 128::0::tail) := by
  unfold read
  split
  next rest =>
    cases p <;> simp [excluded,eq_comm]
  next miss =>
    constructor
    · exact Or.inl
    · rintro (ok|⟨_,_,rfl⟩)
      · exact ok
      · exact False.elim (miss tail rfl)

theorem exact :
    read p xs = some (n,tail) ↔ ∃ front, Spells p n front ∧ xs = front++tail := by
  rw [relation,amount_iff]
  constructor
  · rintro (⟨front,ok,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact ⟨_,Or.inl ok,rfl⟩
    · exact ⟨_,Or.inr ⟨rfl,rfl,rfl⟩,rfl⟩
  · rintro ⟨_,(ok|⟨rfl,rfl,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,ok,rfl⟩
    · exact Or.inr ⟨rfl,rfl,rfl⟩

theorem strict (xs : Bytes) : read .firstByte xs = readAmount xs := by
  unfold read
  split
  · rw [excluded];rfl
  · rfl

end RCompress.Zstd.Seq.Count
