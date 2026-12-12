import RCompress.Formats.Zstd.Block

/-!
Frame syntax only. Checksum values, decompressed sizes and dictionary
identity are semantic constraints checked after header and block parsing.
-/
namespace RCompress.Zstd
open Wire

inductive Frame where
  | standard (header : Header) (blocks : List Block) (checksum : Option Nat)
  | skip (tag : Nat) (metadata : Bytes)
  deriving Repr, BEq

def Trailer : Bool → Option Nat → Bytes → Prop
  | false, none, bs => bs = []
  | true, some n, bs => LEField 4 n bs
  | _, _, _ => False

def readTrailer (enabled : Bool) (xs : Bytes) : Option (Option Nat × Bytes) :=
  if enabled then (readLittle 4 xs).map fun (n,r) => (some n,r)
  else some (none,xs)

theorem trailer_iff {flag : Bool} {xs rest : Bytes} {check : Option Nat} :
    readTrailer flag xs = some (check,rest) ↔
      ∃ b, Trailer flag check b ∧ xs = b ++ rest := by
  cases flag <;> cases check <;>
    simp [readTrailer, Option.map_eq_some_iff, Prod.exists, readLittle_iff, Trailer, leField_iff] <;>
    grind

inductive FrameSpec : Frame → Bytes → Prop where
  | standard {h bs checksum header data tr} : HeaderSpec h header →
    BlockStream h.window bs data → Trailer h.checksum checksum tr →
    FrameSpec (.standard h bs checksum) (header ++ data ++ tr)
  | skip {tag payload tagBytes lenBytes} :
    0x184d2a50 ≤ tag → tag ≤ 0x184d2a5f →
    LEField 4 tag tagBytes → LEField 4 payload.length lenBytes →
    FrameSpec (.skip tag payload) (tagBytes ++ lenBytes ++ payload)

def readFrame (xs : Bytes) : Option (Frame × Bytes) := do
  let (tag, afterMagic) ← readLittle 4 xs
  if tag = 0xfd2fb528 then
    let (h, afterHeader) ← readHeader xs
    let (bs, afterBlocks) ← readBlocks h.window (afterHeader.length / 3) afterHeader
    let (checksum, rest) ← readTrailer h.checksum afterBlocks
    return (.standard h bs checksum, rest)
  else if 0x184d2a50 ≤ tag ∧ tag ≤ 0x184d2a5f then
    let (n, body) ← readLittle 4 afterMagic
    let (payload, rest) ← cut n body
    return (.skip tag payload, rest)
  else none

variable {xs tail : Bytes} {f : Frame} {fs : List Frame}

theorem FrameSpec.progress (spec : FrameSpec f xs) : 8 ≤ xs.length := by
  cases spec with
  | standard head blocks tr =>
    obtain ⟨r, _, _, rfl⟩ := header_shape.mp head
    have := r.size_range
    have := blocks.count
    have := blocks.positive
    rw [List.length_append, List.length_append]
    omega
  | skip _ _ tag len =>
    simp only [List.length_append, tag.1, len.1]
    omega

theorem FrameSpec.read (spec : FrameSpec f xs) (tail : Bytes) :
    readFrame (xs ++ tail) = some (f,tail) := by
  cases spec with
  | @standard h bs cs header data tr he blocks trailer =>
    have tag : readLittle 4 (header ++ data ++ tr ++ tail) =
        some (0xfd2fb528, (header.drop 4 ++ data ++ tr ++ tail)) := by
      obtain ⟨r,_,_,rfl⟩ := header_shape.mp he
      apply readLittle_iff.mpr
      refine ⟨by decide, ?_⟩
      have m : little 4 0xfd2fb528 = magic := by decide +kernel
      rw [m]
      have split : r.bytes = magic ++ r.bytes.drop 4 := by
        simp only [RawHeader.bytes, List.append_assoc]
        rw [show 4 = magic.length by rfl, List.drop_left]
      exact (by rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← split])
    have rh : readHeader (header ++ (data ++ (tr ++ tail))) =
        some (h,data ++ (tr ++ tail)) := header_iff.mpr ⟨header, he, rfl⟩
    have rb := (blocks_iff (xs := data ++ (tr ++ tail)) (tail := tr ++ tail)).mpr
      ⟨data, blocks, rfl⟩
    have rt := (trailer_iff (xs := tr ++ tail) (rest := tail)).mpr ⟨tr,trailer,rfl⟩
    rw [readFrame, tag]
    simp only [List.length_append] at rb
    simp [rh,rb,rt]
  | @skip tag payload tagBytes lenBytes lo hi e1 e2 =>
    obtain ⟨fit,rfl⟩ := leField_iff.mp e1
    obtain ⟨len,rfl⟩ := leField_iff.mp e2
    have read := (cut_iff (tail := tail) (bs := payload ++ tail)).mpr ⟨rfl,rfl⟩
    have other : tag ≠ 0xfd2fb528 := by omega
    simp [readFrame, readLittle_emit fit, readLittle_emit len, lo,hi,other,read]

theorem frame_iff :
    readFrame xs = some (f,tail) ↔ ∃ front, FrameSpec f front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨tag,m⟩, tagEq, eq⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at eq
    split at eq
    next =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, header_iff,
        blocks_iff, trailer_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨_,_,⟨_,he,rfl⟩,_,_,⟨_,blocks,rfl⟩,_,_,⟨_,cs,rfl⟩,rfl,rfl⟩ := eq
      exact ⟨_, .standard he blocks cs, by simp⟩
    next =>
      split at eq
      next range =>
        obtain ⟨fit,rfl⟩ := readLittle_iff.mp tagEq
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, readLittle_iff,
          cut_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨_,_,⟨len,rfl⟩,_,_,⟨rfl,rfl⟩,rfl,rfl⟩ := eq
        exact ⟨_, .skip range.1 range.2 (leField_iff.mpr ⟨fit,rfl⟩)
          (leField_iff.mpr ⟨len,rfl⟩), by simp⟩
      next => contradiction
  · rintro ⟨front, h, rfl⟩
    exact h.read _

inductive Series : List Frame → Bytes → Prop where
  | empty : Series [] []
  | cons {f fs x xs} : FrameSpec f x → Series fs xs → Series (f :: fs) (x ++ xs)

def readSeries : Nat → Bytes → Option (List Frame)
  | 0, xs => if xs = [] then some [] else none
  | n+1, xs => if xs = [] then some [] else do
    let (f, r) ← readFrame xs
    return f :: (← readSeries n r)

theorem Series.count (ok : Series fs xs) : 8 * fs.length ≤ xs.length := by
  induction ok with
  | empty => simp
  | cons h _ ih =>
    rw [List.length_cons, List.length_append]
    have := h.progress
    omega

theorem Series.complete {fuel : Nat} (ok : Series fs xs) (enough : fs.length ≤ fuel) :
    readSeries fuel xs = some fs := by
  induction ok generalizing fuel with
  | empty => cases fuel <;> simp [readSeries]
  | @cons f fs front rest h _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have ne : front ++ rest ≠ [] := List.ne_nil_of_length_pos (by
        rw [List.length_append]
        have := h.progress
        omega)
      simp only [readSeries, ne, ↓reduceIte, h.read, Option.bind_eq_bind, Option.bind_some,
        ih (Nat.le_of_succ_le_succ enough), Option.pure_def]

theorem series_sound {fuel : Nat} (eq : readSeries fuel xs = some fs) : Series fs xs := by
  induction fuel generalizing xs fs with
  | zero =>
    rw [readSeries] at eq
    split at eq
    next e => cases eq; subst xs; exact .empty
    next => contradiction
  | succ n ih =>
    rw [readSeries] at eq
    split at eq
    next e => cases eq; subst xs; exact .empty
    next =>
      obtain ⟨⟨f,r⟩, hx, run⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,first,rfl⟩ := frame_iff.mp hx
      obtain ⟨ys, tail, done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .cons first (ih tail)

theorem series_iff : readSeries (xs.length / 8) xs = some fs ↔ Series fs xs :=
  ⟨series_sound, fun spec => spec.complete (by have := spec.count; omega)⟩

end RCompress.Zstd
