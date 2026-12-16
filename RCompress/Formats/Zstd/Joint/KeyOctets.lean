import RCompress.Formats.Zstd.Joint.PackedPosition

namespace RCompress.Zstd.Joined.Stored.Compact.Layout

/-- Little-endian internal storage, independent of all wire grammars. -/
structure Octets where
  a : UInt8
  b : UInt8
  c : UInt8
  d : UInt8
  e : UInt8
  deriving Inhabited, Repr, DecidableEq, BEq

namespace Octets

abbrev Word := BitVec 40

def split (x : Word) : Octets :=
  let n := x.toNat
  ⟨UInt8.ofNat n,UInt8.ofNat (n/256),UInt8.ofNat (n/65536),
    UInt8.ofNat (n/16777216),UInt8.ofNat (n/4294967296)⟩

def number (q : Octets) :=
  q.a.toNat + 256*(q.b.toNat + 256*(q.c.toNat + 256*(q.d.toNat + 256*q.e.toNat)))

def merge (q : Octets) : Word := BitVec.ofNat 40 q.number

def bytes (q : Octets) : Bytes := [q.a,q.b,q.c,q.d,q.e]

theorem size (q : Octets) : q.bytes.length = 5 := rfl

theorem exact (x : Word) : (split x).number = x.toNat := by
  have := x.isLt
  simp only [number,split,UInt8.toNat_ofNat']
  omega

theorem decode (x : Word) : (split x).merge = x := by
  apply BitVec.eq_of_toNat_eq
  rw [merge,BitVec.toNat_ofNat,exact,Nat.mod_eq_of_lt x.isLt]

theorem bound (q : Octets) : q.number < 2^40 := by
  have := q.a.toNat_lt
  have := q.b.toNat_lt
  have := q.c.toNat_lt
  have := q.d.toNat_lt
  have := q.e.toNat_lt
  unfold number
  omega

theorem unique {x y : Octets} (eq : x.number = y.number) : x = y := by
  have := x.a.toNat_lt
  have := x.b.toNat_lt
  have := x.c.toNat_lt
  have := x.d.toNat_lt
  have := x.e.toNat_lt
  have := y.a.toNat_lt
  have := y.b.toNat_lt
  have := y.c.toNat_lt
  have := y.d.toNat_lt
  have := y.e.toNat_lt
  unfold number at eq
  have convertByte (u v : UInt8) (h : u.toNat = v.toNat) : u = v := by
    simpa only [UInt8.ofNat_toNat] using congrArg UInt8.ofNat h
  cases x;cases y
  dsimp only at *
  simp only [Octets.mk.injEq]
  exact ⟨convertByte _ _ (by omega),convertByte _ _ (by omega),convertByte _ _ (by omega),
    convertByte _ _ (by omega),convertByte _ _ (by omega)⟩

theorem encode (q : Octets) : split q.merge = q := by
  apply unique
  rw [exact,merge,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound q)]

end Octets
end RCompress.Zstd.Joined.Stored.Compact.Layout
