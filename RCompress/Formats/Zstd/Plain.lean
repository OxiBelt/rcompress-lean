import RCompress.Core.Joined
import RCompress.Formats.Zstd.Frames

/-!
Executable profile for raw and RLE frames. Parsing supports the full
envelope syntax. This semantic layer has no dictionary, no compressed
blocks and no checksum. Unknown content length is distinct from zero.
-/
namespace RCompress.Zstd
open Wire

inductive Plain : Block → Bytes → Prop where
  | raw (flag : Bool) (xs : Bytes) : Plain ⟨flag,0,xs.length,xs⟩ xs
  | rle (flag : Bool) (n : Nat) (x : UInt8) : Plain ⟨flag,1,n,[x]⟩ (List.replicate n x)

def plainBlock (k : Nat) (b : Block) : Option Bytes :=
  if b.size ≤ k then
    match b.kind, b.payload with
    | 0, xs => if xs.length = b.size then some xs else none
    | 1, [x] => some (List.replicate b.size x)
    | _, _ => none
  else none

theorem plain_exact : Bounded plainBlock Plain := by
  intro k b a
  constructor
  · intro got
    obtain ⟨flag,kind,n,payload⟩ := b
    simp only [plainBlock] at got
    split at got
    next enough =>
      split at got
      next xs =>
        split at got
        next len =>
          cases got
          subst n
          exact ⟨.raw .., enough⟩
        next => contradiction
      next x =>
        cases got
        exact ⟨.rle .., by simpa using enough⟩
      next => contradiction
    next => contradiction
  · rintro ⟨spec,le⟩
    cases spec <;> simp [plainBlock] at le ⊢ <;> simp [le]

def lengthOK (expected : Option Nat) (n : Nat) :=
  expected = none ∨ expected = some n

instance (e : Option Nat) (n : Nat) : Decidable (lengthOK e n) := by
  unfold lengthOK
  infer_instance

inductive PlainFrame (cap : Nat) : Frame → Bytes → Prop where
  | skip (tag payload) : PlainFrame cap (.skip tag payload) []
  | data {h : Header} {blocks : List Block} {out : Bytes} :
    h.window ≤ cap → h.dictionary = 0 → h.checksum = false →
    Joined Plain blocks out → lengthOK h.content out.length →
    PlainFrame cap (.standard h blocks none) out

def plainFrame (cap k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h blocks check => do
    if h.window ≤ cap ∧ h.dictionary = 0 ∧ h.checksum = false ∧ check = none then
      let out ← concatenate plainBlock k blocks
      if lengthOK h.content out.length then some out else none
    else none

theorem plain_frame_exact (cap : Nat) : Bounded (plainFrame cap) (PlainFrame cap) := by
  intro k f out
  constructor
  · intro got
    cases f with
    | skip => cases got; exact ⟨.skip .., Nat.zero_le _⟩
    | standard h blocks check =>
      rw [plainFrame] at got
      split at got
      next gate =>
        obtain ⟨win,dict,no,rfl⟩ := gate
        obtain ⟨data,body,result⟩ := Option.bind_eq_some_iff.mp got
        obtain ⟨ok,bound⟩ := (concatenate_exact plain_exact ..).mp body
        split at result
        next len => cases result; exact ⟨.data win dict no ok len,bound⟩
        next => contradiction
      next => contradiction
  · rintro ⟨spec,bound⟩
    cases spec with
    | skip => rfl
    | data win dict no blocks len =>
      have eq := (concatenate_exact plain_exact ..).mpr ⟨blocks,bound⟩
      simp [plainFrame, win,dict,no,eq,len]

def PlainStream (cap : Nat) (xs out : Bytes) : Prop :=
  xs ≠ [] ∧ ∃ fs, Series fs xs ∧ Joined (PlainFrame cap) fs out

def decodePlain (cap k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let fs ← readSeries (xs.length / 8) xs
    concatenate (plainFrame cap) k fs

theorem plain_stream_exact (cap : Nat) : Bounded (decodePlain cap) (PlainStream cap) := by
  intro k xs out
  by_cases e : xs = []
  · simp [PlainStream, decodePlain,e]
  · have cat := concatenate_exact (plain_frame_exact cap)
    unfold Bounded at cat
    simp only [decodePlain,e,↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
      series_iff, cat, PlainStream]
    grind

end RCompress.Zstd
