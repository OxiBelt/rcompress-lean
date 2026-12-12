import RCompress.Core.Bytes

/-! Variable-width frame headers, RFC 8878 §3.1.1.1, and the separate
    content-coding window constraint of RFC 9659. -/
namespace RCompress.Zstd

open Wire

def magic : Bytes := [0x28,0xb5,0x2f,0xfd]

structure Descriptor where
  dict : Nat
  checksum : Bool
  unused : Bool
  single : Bool
  content : Nat
  deriving Repr, DecidableEq, BEq

namespace Descriptor

def Valid (d : Descriptor) := d.dict < 4 ∧ d.content < 4

def encode (d : Descriptor) : Nat :=
  d.dict + 4*d.checksum.toNat + 16*d.unused.toNat + 32*d.single.toNat + 64*d.content

def fields (x : Nat) : Descriptor :=
  ⟨x % 4, decide (x / 4 % 2 = 1), decide (x / 16 % 2 = 1), decide (x / 32 % 2 = 1), x / 64⟩

def read (x : Nat) : Option Descriptor :=
  if x < 256 ∧ x / 8 % 2 = 0 then some (fields x) else none

def windowBytes (d : Descriptor) := if d.single then 0 else 1

def dictBytes (d : Descriptor) :=
  match d.dict with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

def sizeBytes (d : Descriptor) :=
  match d.content with
  | 0 => if d.single then 1 else 0
  | 1 => 2
  | 2 => 4
  | _ => 8

theorem fits {d : Descriptor} (ok : d.Valid) : d.encode < 256 := by
  rcases d with ⟨dict, c, u, s, f⟩
  cases c <;> cases u <;> cases s <;> simp [Valid, encode] at * <;> omega

theorem fields_valid {x : Nat} (ok : x < 256) : (fields x).Valid := by
  unfold Valid fields
  simp only
  omega

theorem reconstruction {x : Nat} (reserved : x / 8 % 2 = 0) :
    (fields x).encode = x := by
  have bit (n : Nat) : (decide (n % 2 = 1)).toNat = n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  simp only [encode, fields, bit]
  omega

theorem read_encode {d : Descriptor} (ok : d.Valid) : read d.encode = some d := by
  have bits : d.encode / 8 % 2 = 0 := by
    unfold Valid at ok
    unfold encode
    have cb : d.checksum.toNat ≤ 1 := by cases d.checksum <;> decide
    omega
  rw [read, ite_eq_left ⟨fits ok,bits⟩]
  rcases d with ⟨dict, c, u, s, f⟩
  cases c <;> cases u <;> cases s <;>
    simp only [fields, Option.some.injEq, Descriptor.mk.injEq, decide_eq_true_eq,
      decide_eq_false_iff_not] <;> simp [Valid, encode] at * <;> omega

theorem read_iff {x : Nat} {d : Descriptor} :
    read x = some d ↔ d.Valid ∧ x = d.encode := by
  constructor
  · rw [read]
    split
    next h =>
      intro e
      cases e
      exact ⟨fields_valid h.1,(reconstruction h.2).symm⟩
    next => simp
  · rintro ⟨ok,rfl⟩
    exact read_encode ok

end Descriptor

def windowSize (wd : Nat) :=
  let base := 2^(10 + wd / 8)
  base + (base / 8) * (wd % 8)

structure Header where
  window : Nat
  dictionary : Nat
  content : Option Nat
  checksum : Bool
  deriving Repr, DecidableEq, BEq

structure RawHeader where
  desc : Descriptor
  wd : Nat
  dict : Nat
  size : Nat
  deriving Repr, DecidableEq, BEq

namespace RawHeader

def Valid (r : RawHeader) :=
  r.desc.Valid ∧ r.wd < 2^(8*r.desc.windowBytes) ∧
  r.dict < 2^(8*r.desc.dictBytes) ∧ r.size < 2^(8*r.desc.sizeBytes)

def meaning (r : RawHeader) : Header :=
  let n := if r.desc.sizeBytes = 2 then r.size + 256 else r.size
  ⟨if r.desc.single then n else windowSize r.wd, r.dict,
    if r.desc.sizeBytes = 0 then none else some n, r.desc.checksum⟩

def bytes (r : RawHeader) : Bytes :=
  magic ++ little 1 r.desc.encode ++ little r.desc.windowBytes r.wd ++
    little r.desc.dictBytes r.dict ++ little r.desc.sizeBytes r.size

theorem size_range (r : RawHeader) : 6 ≤ r.bytes.length ∧ r.bytes.length ≤ 18 := by
  have a : r.desc.windowBytes ≤ 1 := by unfold Descriptor.windowBytes; split <;> decide
  have b : r.desc.dictBytes ≤ 4 := by unfold Descriptor.dictBytes; split <;> decide
  have c : r.desc.sizeBytes ≤ 8 := by
    unfold Descriptor.sizeBytes
    split <;> first | decide | (split <;> decide)
  have d : 1 ≤ r.desc.windowBytes + r.desc.sizeBytes := by
    unfold Descriptor.windowBytes Descriptor.sizeBytes
    split <;> split <;> simp_all
  simp only [bytes, List.length_append, little_length, show magic.length = 4 by rfl]
  omega

end RawHeader

/-- Header syntax specifies the magic and independent little-endian
    field relations for every supplied field, including zero widths. -/
def HeaderSpec (h : Header) (bs : Bytes) : Prop :=
  ∃ r : RawHeader, ∃ flags wd dict size : Bytes, r.desc.Valid ∧
    LEField 1 r.desc.encode flags ∧ LEField r.desc.windowBytes r.wd wd ∧
    LEField r.desc.dictBytes r.dict dict ∧ LEField r.desc.sizeBytes r.size size ∧
    h = r.meaning ∧ bs = magic ++ flags ++ wd ++ dict ++ size

def readHeader (bs : Bytes) : Option (Header × Bytes) := do
  let (tag, x) ← cut 4 bs
  if tag ≠ magic then none else
    let (f, x) ← readLittle 1 x
    let d ← Descriptor.read f
    let (wd, x) ← readLittle d.windowBytes x
    let (dict, x) ← readLittle d.dictBytes x
    let (size, rest) ← readLittle d.sizeBytes x
    return ((RawHeader.mk d wd dict size).meaning, rest)

theorem header_shape {h : Header} {bs : Bytes} :
    HeaderSpec h bs ↔ ∃ r : RawHeader, r.Valid ∧ h = r.meaning ∧ bs = r.bytes := by
  simp only [HeaderSpec, leField_iff]
  constructor
  · rintro ⟨r,_,_,_,_,v,⟨_,rfl⟩,⟨w,rfl⟩,⟨d,rfl⟩,⟨f,rfl⟩,rfl,rfl⟩
    exact ⟨r,⟨v,w,d,f⟩,rfl,rfl⟩
  · rintro ⟨r,⟨v,w,d,f⟩,rfl,rfl⟩
    exact ⟨r,_,_,_,_,v,⟨Descriptor.fits v,rfl⟩,⟨w,rfl⟩,⟨d,rfl⟩,⟨f,rfl⟩,rfl,rfl⟩

theorem readHeader_emit {r : RawHeader} (ok : r.Valid) (rest : Bytes) :
    readHeader (r.bytes ++ rest) = some (r.meaning, rest) := by
  have tag (xs : Bytes) : cut 4 (magic ++ xs) = some (magic, xs) := cut_iff.mpr ⟨rfl,rfl⟩
  have f (xs : Bytes) : readLittle 1 (little 1 r.desc.encode ++ xs) = some (r.desc.encode,xs) :=
    readLittle_emit (Descriptor.fits ok.1) xs
  simp [readHeader, RawHeader.bytes, tag, f, Descriptor.read_encode ok.1,
    readLittle_emit ok.2.1, readLittle_emit ok.2.2.1, readLittle_emit ok.2.2.2]

theorem header_iff {h : Header} {bs rest : Bytes} :
    readHeader bs = some (h,rest) ↔ ∃ front, HeaderSpec h front ∧ bs = front ++ rest := by
  constructor
  · intro run
    obtain ⟨⟨tag,x⟩, he, eq⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,rfl⟩ := cut_iff.mp he
    by_cases e : tag = magic
    · subst tag
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Prod.exists, readLittle_iff, Descriptor.read_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨_,_,⟨_,rfl⟩,d,⟨v,rfl⟩,wd,_,⟨w,rfl⟩,id,_,⟨di,rfl⟩,sz,_,⟨s,rfl⟩,rfl,rfl⟩ := eq
      exact ⟨_, header_shape.mpr ⟨⟨d,wd,id,sz⟩, ⟨v,w,di,s⟩,rfl,rfl⟩,
        by simp [RawHeader.bytes]⟩
    · simp [e] at eq
  · rintro ⟨_,spec,rfl⟩
    obtain ⟨r,ok,rfl,rfl⟩ := header_shape.mp spec
    exact readHeader_emit ok _

def httpMax : Nat := 8388608

def httpHeader (h : Header) := h.window ≤ httpMax

def admitted (cap : Nat) (h : Header) : Bool := decide (h.window ≤ cap)

theorem http_window_accept {cap : Nat} {h : Header} (budget : httpMax ≤ cap) (ok : httpHeader h) :
    admitted cap h = true := decide_eq_true (Nat.le_trans ok budget)

theorem http_window_exact (h : Header) : admitted httpMax h = true ↔ httpHeader h :=
  decide_eq_true_iff

end RCompress.Zstd
