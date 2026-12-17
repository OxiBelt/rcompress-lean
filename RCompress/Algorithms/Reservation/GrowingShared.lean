import RCompress.Algorithms.Reservation.GrowingStream

import RCompress.Formats.Shared.Stream

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

/-- The dictionary record chooses its own size mode. The following
    compressed stream is decoded with Shared Brotli syntax enabled. -/
def shared (q : Settings) (s : Standard) (large : Bool) (dict : Bytes) (parts : List Bytes) :
    Option Bytes := do
  let d ← Shared.File.read large dict
  Growth.decode q s.context (d.compile s) true parts

theorem sharedEq (q : Settings) (s : Standard) (large : Bool) (dict : Bytes)
    (parts : List Bytes) :
    shared q s large dict parts = Shared.decompress s large dict q.limit parts.flatten := by
  simp only [shared,Shared.decompress,Shared.inflate,decodeEq]

theorem sharedIff (q : Settings) (s : Standard) (large : Bool) (dict : Bytes)
    (parts : List Bytes) (out : Bytes) :
    shared q s large dict parts = some out ↔
      out.length ≤ q.limit ∧ Shared.Represents s large dict parts.flatten out := by
  rw [sharedEq,Shared.decompress_iff]

theorem withPreset (q : Settings) (s : Standard) {large : Bool}
    {d : Shared.File} (ok : d.Valid large) (parts : List Bytes) :
    shared q s large d.put parts = Growth.decode q s.context (d.compile s) true parts := by
  rw [sharedEq,Shared.via_file _ ok,decodeEq,Shared.inflate]

theorem missing {large : Bool} {dict : Bytes} (bad : Shared.File.read large dict = none)
    (q : Settings) (s : Standard) (parts : List Bytes) :
    shared q s large dict parts = none := by
  simp [shared,bad]

end RCompress.Brotli.Growth
