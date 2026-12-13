import Checks.Common

namespace Checks
open RCompress Wire Brotli Encode

def brotliPhrases : IO Unit := do
  let some codec := standard | throw <| IO.userError "standard data"
  let first := "abcd".toUTF8.toList
  let xs := (List.replicate 5 first).flatten
  for hidden in [false,true] do
    for index in [Index.mk 0 0,numeric (Config.params {}) 4] do
      if hidden && index.code != 0 then continue
      let packets : List Packet := [⟨first,16,hidden,some index⟩]
      let some plan := train .payload {} packets | throw <| IO.userError "training"
      let wire := Packed.write 16 {} xs.length plan.books packets
      verify "recent and explicit" (Brotli.decompress codec xs.length wire == some xs &&
        wire.length == sizeBytes 16 {} xs.length plan packets)
      verify "reference packet" (wire == Encode.emit 16 {} xs.length plan.books packets)
  let src := Encode.greedy 16 3 1024 4
  for input in [[],[0],List.replicate 7 0,List.replicate 120 3,xs,xs++[55],
      (List.range 256).map UInt8.ofNat] do
    for method in [Method.payload,.sweep] do
      let config := Config.mk 3 15
      let selected := baseline 16 method config
      let wire := adaptive src selected input
      verify "adaptive reconstruction" (decompress codec input.length wire == some input &&
        wire.length ≤ storedSize input.length)
      if !input.isEmpty then
        let some raw := compress src selected input | throw <| IO.userError "missing packet stream"
        verify "coded reconstruction" (decompress codec input.length raw == some input &&
          decompress codec (input.length-1) raw == none)
  IO.println "Brotli indexed packets, recent aliases and three trained books passed"

end Checks
