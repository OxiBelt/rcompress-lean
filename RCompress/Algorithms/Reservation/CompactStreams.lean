import RCompress.Algorithms.Reservation.CompactPrices
import RCompress.Algorithms.Reservation.GrowingShared

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

def decode (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :=
  (Trim.consume q ctx src ext (fun a x => a++x) (#[] : LZ.Buffer) parts).map Array.toList

def shared (q : Settings) (s : Standard) (big : Bool) (dict : Bytes) (parts : List Bytes) :
    Option Bytes := do
  let d ← Shared.File.read big dict
  Trim.decode q s.context (d.compile s) true parts

theorem decodeEq (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    Trim.decode q ctx src ext parts = Brotli.decode ctx src ext q.limit parts.flatten := by
  rw [Trim.decode,consumeEq,← Growth.decodeEq q ctx src ext parts]
  rfl

theorem sharedEq (q : Settings) (s : Standard) (big : Bool) (dict : Bytes) (parts : List Bytes) :
    Trim.shared q s big dict parts = Shared.decompress s big dict q.limit parts.flatten := by
  simp only [Trim.shared,Shared.decompress,Shared.inflate,Trim.decodeEq]

theorem recovers {ctx : ContextTables} {src : Sources} {ext : Bool}
    {wire xs : Bytes} (ok : Brotli.Stream ctx src ext wire xs)
    (q : Settings) (parts : List Bytes) (eq : parts.flatten = wire) :
    Trim.decode q ctx src ext parts = if xs.length ≤ q.limit then some xs else none := by
  rw [Trim.decodeEq,← Growth.decodeEq q ctx src ext parts,Growth.recover ok q parts eq]

end Trim

end RCompress.Brotli.Growth
