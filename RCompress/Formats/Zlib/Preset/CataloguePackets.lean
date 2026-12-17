import RCompress.Formats.Zlib.Preset.CommonTrailer

import RCompress.Formats.Zlib.ZlibStream

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

/-- A reference replay over a reusable packet sequence, one candidate at a time. -/
def packets (ds : List Bytes) (k : Nat) (parts : List Bytes) :=
  solve (fun d => Incremental.decode d k parts) (none :: ds.map some)

theorem packetEq (ds : List Bytes) (k : Nat) (parts : List Bytes) :
    packets ds k parts = oracle ds k parts.flatten := by
  have agree : (fun d => Incremental.decode d k parts) =
      (fun d => Zlib.decode d k parts.flatten) :=
    funext fun d => Incremental.identical d k parts
  rw [packets,agree,oracle]

theorem partition (ds : List Bytes) (k : Nat) {parts chunks : List Bytes}
    (eq : parts.flatten = chunks.flatten) :
    packets ds k parts = packets ds k chunks := by rw [packetEq,packetEq,eq]

theorem optimized {ds : List Bytes} {db : Index} (valid : ValidIndex ds db)
    (k : Nat) (parts : List Bytes) :
    decode db k parts.flatten = packets ds k parts := by rw [full valid,packetEq]

theorem restricted (d : Bytes) (k : Nat) (parts : List Bytes) :
    packets [d] k parts = Answer.absent.add (Incremental.decode (some d) k parts) := by
  rw [packetEq,single,Incremental.identical]

theorem noDictionary (k : Nat) (parts : List Bytes) :
    packets [] k parts = Answer.absent.add (Incremental.decode none k parts) := rfl

end Catalogue

end RCompress.Zlib.Preset
