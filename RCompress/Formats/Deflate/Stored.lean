import RCompress.Core.Tail

namespace RCompress.Deflate.Stored
open Wire

/-- Ignored alignment bits have no value constraint. Length and one's
    complement are sixteen-bit little-endian integers. -/
inductive Spec (pad : Nat) : Bytes → Bits → Prop where
  | block {xs : Bytes} {ignored len check : Bits} {inverse : Nat} :
    ignored.length = pad → Field 16 xs.length len → Field 16 inverse check →
    xs.length + inverse = 65535 →
    Spec pad xs (ignored ++ len ++ check ++ unpack xs)

def readRaw (n : Nat) (bs : Bits) : Option (Bytes × Bits) :=
  let bits := bs.take (8*n)
  if bits.length = 8*n then some (groups bits, bs.drop (8*n)) else none

variable {bs rest : Bits} {xs : Bytes} {pad k n : Nat}

theorem raw_iff : readRaw n bs = some (xs,rest) ↔
    xs.length = n ∧ bs = unpack xs ++ rest := by
  constructor
  · intro got
    simp only [readRaw] at got
    split at got
    next len =>
      cases got
      have eq := unpack_groups (bs.take (8*n)) (by omega)
      have size := congrArg List.length eq
      rw [unpack_length] at size
      exact ⟨by omega, by rw [eq,List.take_append_drop]⟩
    next => contradiction
  · rintro ⟨rfl,rfl⟩
    rw [readRaw,← unpack_length xs]
    simp only [List.take_left,List.drop_left,↓reduceIte,groups_unpack]

def read (pad k : Nat) (bs : Bits) : Option (Bytes × Bits) := do
  if (bs.take pad).length = pad then
    let (n,t) ← readLow 16 (bs.drop pad)
    let (inv,r) ← readLow 16 t
    if n + inv = 65535 ∧ n ≤ k then readRaw n r else none
  else none

theorem read_iff : read pad k bs = some (xs,rest) ↔
    xs.length ≤ k ∧ ∃ front, Spec pad xs front ∧ bs = front ++ rest := by
  constructor
  · intro got
    rw [read] at got
    split at got
    next len =>
      obtain ⟨⟨n,t⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨⟨inv,r⟩,second,endEq⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at endEq
      split at endEq
      next good =>
        obtain ⟨size,rfl⟩ := raw_iff.mp endEq
        obtain ⟨_,fc,h⟩ := (readLow_exact ..).mp first
        obtain ⟨_,sc,rfl⟩ := (readLow_exact ..).mp second
        subst n
        refine ⟨good.2,_,.block len fc sc good.1,?_⟩
        have e := List.take_append_drop pad bs
        rw [h] at e
        simpa only [List.append_assoc] using e.symm
      next => contradiction
    next => contradiction
  · rintro ⟨le,_,spec,rfl⟩
    cases spec with
    | @block ignored len check inv size a b eq =>
      obtain ⟨la,rfl⟩ := field_iff.mp a
      obtain ⟨lb,rfl⟩ := field_iff.mp b
      subst pad
      have run := (raw_iff (bs := unpack xs ++ rest) (rest := rest)).mpr ⟨rfl,rfl⟩
      simp only [read,List.append_assoc,List.take_left,List.drop_left,↓reduceIte,readLow_emit la,
        readLow_emit lb,Option.bind_eq_bind,Option.bind_some,eq,le,and_self,run]

def write (pad : Nat) (xs : Bytes) :=
  List.replicate pad false ++ low 16 xs.length ++ low 16 (65535-xs.length) ++ unpack xs

theorem write_valid (le : xs.length ≤ 65535) (pad : Nat) : Spec pad xs (write pad xs) :=
  .block List.length_replicate (field_iff.mpr ⟨by omega,rfl⟩)
    (field_iff.mpr ⟨by omega,rfl⟩) (by omega)

theorem write_count (pad : Nat) (xs : Bytes) :
    (write pad xs).length = pad + 32 + 8*xs.length := by
  simp [write]; omega

end RCompress.Deflate.Stored
