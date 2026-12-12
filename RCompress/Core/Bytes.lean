import RCompress.Core.Packing
import RCompress.Spec.LZ

namespace RCompress.Wire

/-- Byte widths, independent of the host byte order. -/
def little (n x : Nat) : Bytes := pack (low (8*n) x)
def big (n x : Nat) : Bytes := (little n x).reverse

def LEField (n x : Nat) (bs : Bytes) := bs.length = n ∧ value (unpack bs) = x
def BEField (n x : Nat) (bs : Bytes) := LEField n x bs.reverse

@[simp] theorem little_length (n x : Nat) : (little n x).length = n := by
  rw [little, pack_length, low_length]
  omega

@[simp] theorem big_length (n x : Nat) : (big n x).length = n := by
  simp [big]

theorem unpack_little (n x : Nat) : unpack (little n x) = low (8*n) x := by
  rw [little, unpack_pack, align_already (by simp)]

variable {n x : Nat} {bs tail front : Bytes}

theorem leField_iff : LEField n x bs ↔ x < 2^(8*n) ∧ bs = little n x := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have e := unpack_length bs
    rw [little, ← e, low_value, pack_unpack]
    exact ⟨value_bound _, rfl⟩
  · rintro ⟨ok, rfl⟩
    exact ⟨little_length .., by rw [unpack_little, value_low ok]⟩

theorem beField_iff : BEField n x bs ↔ x < 2^(8*n) ∧ bs = big n x := by
  rw [BEField, leField_iff, big]
  constructor
  · rintro ⟨ok, e⟩
    rw [← e, List.reverse_reverse]
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨ok,List.reverse_reverse _⟩

abbrev ByteReader (α : Type) := Bytes → Option (α × Bytes)

def cut (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  let a := bs.take n
  if a.length = n then some (a, bs.drop n) else none

theorem cut_iff : cut n bs = some (front,tail) ↔ front.length = n ∧ bs = front ++ tail := by
  constructor
  · intro e
    simp only [cut] at e
    split at e
    next len => cases e; exact ⟨len,(List.take_append_drop _ _).symm⟩
    next => contradiction
  · rintro ⟨rfl,rfl⟩
    simp [cut]

def readLittle (n : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  (cut n bs).map fun (a, rest) => (value (unpack a), rest)

def readBig (n : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  (cut n bs).map fun (a, rest) => (value (unpack a.reverse), rest)

theorem readLittle_iff :
    readLittle n bs = some (x,tail) ↔ x < 2^(8*n) ∧ bs = little n x ++ tail := by
  constructor
  · intro got
    obtain ⟨⟨a,t⟩, h, eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    obtain ⟨len,rfl⟩ := cut_iff.mp h
    obtain ⟨ok,re⟩ := leField_iff.mp (show LEField n (value (unpack a)) a from ⟨len,rfl⟩)
    exact ⟨ok,congrArg (· ++ tail) re⟩
  · rintro ⟨ok,rfl⟩
    have split := (cut_iff (tail := tail) (bs := little n x ++ tail)).mpr ⟨little_length ..,rfl⟩
    simp [readLittle, split, unpack_little, value_low ok]

theorem readBig_iff :
    readBig n bs = some (x,tail) ↔ x < 2^(8*n) ∧ bs = big n x ++ tail := by
  constructor
  · intro got
    obtain ⟨⟨a,t⟩, h, eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    obtain ⟨len,rfl⟩ := cut_iff.mp h
    obtain ⟨ok,re⟩ := beField_iff.mp
      (show BEField n (value (unpack a.reverse)) a from ⟨by simp [len],rfl⟩)
    exact ⟨ok,congrArg (· ++ tail) re⟩
  · rintro ⟨ok,rfl⟩
    have split := (cut_iff (tail := tail) (bs := big n x ++ tail)).mpr ⟨big_length ..,rfl⟩
    rw [readBig, split]
    simp [big, unpack_little, value_low ok]

theorem readLittle_emit (ok : x < 2^(8*n)) (tail : Bytes) :
    readLittle n (little n x ++ tail) = some (x,tail) := readLittle_iff.mpr ⟨ok,rfl⟩

theorem readBig_emit (ok : x < 2^(8*n)) (tail : Bytes) :
    readBig n (big n x ++ tail) = some (x,tail) := readBig_iff.mpr ⟨ok,rfl⟩

end RCompress.Wire
