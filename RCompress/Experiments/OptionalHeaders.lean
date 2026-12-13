import RCompress.Formats.Gzip.HeaderCheckpoint
import RCompress.Formats.Gzip.Member

namespace RCompress.Experiments.OptionalHeaders
open Gzip

def metadata (flags : Nat) (large : Bool) : Header :=
  let b : Base := ⟨UInt8.ofNat (flags%32),123456789,2,255⟩
  let data := List.replicate (if large then 65531 else 3) (17 : UInt8)
  let text := if large then 65537 else 7
  ⟨b,if b.flag 2 then (Subfield.mk 65 112 data).bytes else [],
    if b.flag 3 then List.replicate text 201 else [],
    if b.flag 4 then List.replicate text 87 else []⟩

theorem either (f : Bool) (n : Nat) (b : UInt8) (pos : b ≠ 0) :
    Text f (if f then List.replicate n b else []) := by
  cases f <;> simp [Text,Ne.symm pos]

theorem valid (flags : Nat) (large : Bool) : (metadata flags large).Valid := by
  let b : Base := ⟨UInt8.ofNat (flags%32),123456789,2,255⟩
  have ok : b.Valid := by
    simp [b,Base.Valid,UInt8.toNat_ofNat'];omega
  refine ⟨ok,?_,either (b.flag 3) _ _ (by decide),either (b.flag 4) _ _ (by decide)⟩
  dsimp only [metadata]
  unfold Extra
  split
  next on =>
    simp only [Subfield.bytes,List.length_append,List.length_cons,List.length_nil,
      Wire.little_length,List.length_replicate]
    split <;> decide
  next => rfl

def packet (flags : Nat) (large : Bool) (xs : Bytes) :=
  Gzip.wrap (metadata flags large) xs (Deflate.store xs)

theorem roundtrip (flags : Nat) (large : Bool) (xs : Bytes) :
    Gzip.decode xs.length (packet flags large xs) = some xs :=
  Gzip.decode_iff.mpr ⟨Nat.le_refl _,(Gzip.wrap_spec (valid ..) (Deflate.store_valid ..)).file⟩

end RCompress.Experiments.OptionalHeaders
