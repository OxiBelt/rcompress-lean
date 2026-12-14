import RCompress.Formats.Zstd.PatchFixed
import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.Compact
open Seq.Count

inductive Execution (p : Rule) (c : Context) : Tracks → Bytes → List Block → Bytes → Tracks → Prop where
  | nil (s h) : Execution p c s h [] [] s
  | cons {s u t h b bs a z} : AllowsPart p c s h b a u →
    Execution p c u (h++a) bs z t → Execution p c s h (b::bs) (a++z) t

inductive Output (p : Rule) (cfg : Policy) : Frame → Bytes → Prop where
  | skip (tag payload) : Output p cfg (.skip tag payload) []
  | standard {h : Header} {bs cs d out last} :
    h.window ≤ cfg.maxWindow → chooseDictionary cfg h.dictionary = some d →
    Execution p (context cfg h d) d.tracks [] bs out last →
    lengthOK h.content out.length → Check out h.checksum cs →
    Output p cfg (.standard h bs cs) out

def Accepts (p : Rule) (cfg : Policy) (xs out : Bytes) :=
  xs ≠ [] ∧ ∃ fs, Series fs xs ∧ Joined (Output p cfg) fs out

def lower (p : Rule) : Frame → Frame
  | .skip tag data => .skip tag data
  | .standard h bs cs => .standard h (bs.map (patch p)) cs

variable {p : Rule} {cfg : Policy} {f : Frame} {fs : List Frame} {c : Context}
  {s t : Tracks} {bs : List Block} {h xs out : Bytes}

theorem executes : Decoded c s h (bs.map (patch p)) out t ↔ Execution p c s h bs out t := by
  constructor
  · intro ok
    induction bs generalizing s h out with
    | nil => cases ok;exact .nil ..
    | cons b bs ih =>
      cases ok with
      | cons first rest => exact .cons (transfer_part.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => exact .nil ..
    | cons first _ ih => exact .cons (transfer_part.mpr first) ih

theorem output : FrameOutput cfg (lower p f) out ↔ Output p cfg f out := by
  constructor
  · intro ok
    cases f with
    | skip => cases ok;exact .skip ..
    | standard =>
      cases ok with
      | standard win dict done size sum => exact .standard win dict (executes.mp done) size sum
  · intro ok
    cases ok with
    | skip => exact .skip ..
    | standard win dict done size sum => exact .standard win dict (executes.mpr done) size sum

theorem joined : Joined (FrameOutput cfg) (fs.map (lower p)) out ↔ Joined (Output p cfg) fs out := by
  constructor
  · intro ok
    induction fs generalizing out with
    | nil => cases ok;exact .nil
    | cons f fs ih =>
      cases ok with
      | cons first rest => exact .cons (output.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => exact .nil
    | cons first _ ih => exact .cons (output.mpr first) ih

theorem standard : Accepts .firstByte cfg xs out ↔ Stream cfg xs out := by
  have raw : AllowsPart .firstByte = Part := by
    funext c old hist b a new
    apply propext
    have eq := step_iff (p := .firstByte) (c := c) (old := old) (h := hist)
      (k := a.length) (b := b) (out := a) (new := new)
    rw [agrees,part_iff] at eq
    simpa using eq.symm
  have states : Execution .firstByte = Decoded := by
    funext c old hist bs ys new
    apply propext
    constructor
    · intro ok
      induction ok with
      | nil => exact .nil ..
      | cons first _ ih => rw [raw] at first;exact .cons first ih
    · intro ok
      induction ok with
      | nil => exact .nil ..
      | cons first _ ih => exact .cons (by rwa [raw]) ih
  have frames : Output .firstByte cfg = FrameOutput cfg := by
    funext f bytes
    apply propext
    constructor
    · intro ok
      cases ok with
      | skip => exact .skip ..
      | standard win dict done size sum =>
        rw [states] at done;exact .standard win dict done size sum
    · intro ok
      cases ok with
      | skip => exact .skip ..
      | standard win dict done size sum =>
        exact .standard win dict (by rwa [states]) size sum
  rw [Accepts,frames];rfl

end RCompress.Zstd.Compact
