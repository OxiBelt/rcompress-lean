import RCompress.Formats.Zstd.Catalogue.RegistryFrame

import RCompress.Formats.Zstd.StreamSeries

namespace RCompress.Zstd.Catalogue

open Wire

def Accepts (c : Contract) (es : List Entry) (xs out : Bytes) : Prop :=
  Valid c es ∧ xs ≠ [] ∧ ∃ fs, Series fs xs ∧ Joined (Delivers c es) fs out

def decodeWith (c : Contract) (es : List Entry) (k : Nat) (parts : List Bytes) : Option Bytes := do
  let s ← (provision c es).toOption
  Incremental.file s.settings k parts

variable {c : Contract} {es : List Entry} {s : Store c} {xs out : Bytes}
  {k : Nat} {parts : List Bytes}

theorem streamIff (hit : provision c es = .ok s) :
    Stream s.settings xs out ↔ Accepts c es xs out := by
  have same : FrameOutput s.settings = Delivers c es :=
    funext fun _ => funext fun _ => propext (frameIff hit)
  have valid := (complete (provisionIff.mp hit)).1
  rw [Stream,Accepts,and_iff_right valid,same]

theorem fileIff (hit : provision c es = .ok s) :
    Incremental.file s.settings k parts = some out ↔
      Accepts c es parts.flatten out ∧ out.length ≤ k := by
  rw [Incremental.file_exact,streamIff hit]

theorem readIff :
    decodeWith c es k parts = some out ↔ Accepts c es parts.flatten out ∧ out.length ≤ k := by
  rw [decodeWith]
  cases hit : provision c es with
  | error f =>
    have bad : ¬Valid c es := by rw [← provisionable,hit];simp
    simp [Except.toOption,Accepts,bad]
  | ok s => exact fileIff hit

theorem partition {a b : List Bytes} (same : a.flatten = b.flatten) (c : Contract)
    (es : List Entry) (k : Nat) :
    decodeWith c es k a = decodeWith c es k b := by
  apply Option.ext
  intro x
  rw [readIff,readIff,same]

end RCompress.Zstd.Catalogue
