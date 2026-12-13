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
  let ps := Encode.Cache.path
  let mode := Config.mk 3 15
  let packets := nearest mode {} ps
  let some book := train .sweep mode packets | throw <| IO.userError "schedule"
  let bytes := Packed.write 16 mode 20 book.books packets
  verify "eight reachable states" ((Encode.Cache.row ((Encode.Cache.initial {}).scan ps).allowed).selected.length == 8)
  verify "schedule output" (decompress codec 20 bytes == some (List.replicate 20 65))
  for m in [0,1,7,8,9,10,11,12,17,18,25,26,33,34,255,65536] do
    let final := tailMenu (List.replicate m 42)
    let one := final.all fun p => p.distance.isNone
    verify "ignored terminal copy" (one && final.length == (if m < 10 then 40 else 24))
  for wire in [Surprise.localBits,Surprise.savedBits] do
    verify "push versus hold witness" (decompress codec 14 wire == some Surprise.source)
  let seeds := [baseline 16 .sweep mode,trainedWith .sweep (recentPolicy 16 mode)]
  for initial in seeds do
    let input := xs ++ [75,76,77] ++ xs ++ xs
    let some raw := compress src initial input | throw <| IO.userError "seed"
    let some frozen := compress src (Optimal.improve initial) input | throw <| IO.userError "fixed"
    let some again := compress src (Optimal.iterate .sweep 3 initial) input | throw <| IO.userError "multi"
    verify "fixed and refitted" (again.length ≤ frozen.length && frozen.length ≤ raw.length &&
      decompress codec input.length again == some input && decompress codec input.length frozen == some input)
  for b in [true,false] do
    for k in [0,1,2,15,129,257] do
      let wire := Late.bytes b k
      let n := Late.size k
      verify "delayed reference" (decompress codec n wire == some (Late.repeated n) &&
        decompress codec (n-1) wire == none && (unpack wire)[(Late.shared k).length]? == some b)
  for k in [4,5,17] do
    let ps := Optimal.Burst.segment 4 (Optimal.Burst.Work.sample k)
    let xs := Late.repeated (4+70*k)
    let some initial := train .sweep mode (nearest mode {} ps) | throw <| IO.userError "repeated"
    let some full := Optimal.usingEngine Optimal.backward mode initial ps | throw <| IO.userError "table"
    for limit in [1,5,9] do
      let some x := Optimal.usingEngine (Optimal.Burst.engine limit) mode initial ps
        | throw <| IO.userError "hybrid"
      let some y := Optimal.usingEngine (Optimal.Burst.Columns.accelerated limit) mode initial ps
        | throw <| IO.userError "shared ticket computation"
      verify "shared table" (y.packets == x.packets && y.put 16 xs.length == x.put 16 xs.length)
      verify "run summary" (x.price 16 xs.length == full.price 16 xs.length &&
        decompress codec xs.length (x.put 16 xs.length) == some xs)
  IO.println "Brotli indexed packets, recent aliases and three trained books passed"

end Checks
