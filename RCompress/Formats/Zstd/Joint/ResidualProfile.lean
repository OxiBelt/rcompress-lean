import RCompress.Formats.Zstd.Joint.ResidualSolver
import RCompress.Formats.Zstd.Joint.BitClasses

namespace RCompress.Zstd.Joined.Stored.Compact.Packed
open LZ

def slot : Option Nat → Nat
  | none => 0
  | some j => j+1

def recover : Nat → Option Nat
  | 0 => none
  | j+1 => some j

theorem inverse (a : Option Nat) : recover (slot a) = a := by cases a <;> rfl

theorem limit (k : Kind) (h n : Nat) : slot (k.code h n) ≤ k.shape.stop+1 := by
  cases eq : k.code h n with
  | none => exact Nat.zero_le _
  | some j =>
    have low := Kind.inRange eq
    unfold Kind.top at low
    rw [slot]
    split at low <;> omega

def value (s : Position) :=
  slot s.key.lit + 8192 * (slot s.key.seq + 32768 * Joined.code s.late)

def pack (s : Position) : BitVec 49 := BitVec.ofNat 49 (value s)

def unpack (i : Nat) (b : BitVec 49) : Position :=
  let m := b.toNat
  ⟨i,restore (m/268435456),⟨recover (m%8192),recover (m/8192%32768)⟩⟩

theorem bounds (u : Bool) (i : Nat) (ts : List Token) :
    slot (signature u i ts).lit < 8192 ∧ slot (signature u i ts).seq < 32768 := by
  constructor
  · have le := limit (litKind u) i (Group.pool ts).length
    have eq : (litKind u).shape.stop = 4096 := by cases u <;> rfl
    change slot ((litKind u).code _ _) < _
    omega
  · have le := limit .sequences (i/3) (count ts)
    exact Nat.lt_of_le_of_lt le (by decide)

theorem exact (u : Bool) (i : Nat) {ts : List Token} (small : ts.length ≤ 131072) :
    let s := atRow u i ts
    value s < 2^49 ∧ unpack i (pack s) = s := by
  have ⟨a,b⟩ := bounds u i ts
  have ⟨inv,c⟩ := Joined.inverse (limited ts)
  let s := atRow u i ts
  have lt : value s < 2^49 := by
    simp only [s,value,atRow]
    omega
  have low : value s % 8192 = slot s.key.lit := by
    simp only [s,value,atRow]
    omega
  have mid : value s / 8192 % 32768 = slot s.key.seq := by
    simp only [s,value,atRow]
    omega
  have high : value s / 268435456 = Joined.code s.late := by
    simp only [s,value,atRow]
    omega
  refine ⟨lt,?_⟩
  change unpack i (pack s) = s
  have round : restore (Joined.code s.late) = s.late := inv
  simp only [unpack,pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,low,mid,high,inverse,round]
  rfl

end RCompress.Zstd.Joined.Stored.Compact.Packed
