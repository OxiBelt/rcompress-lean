import RCompress.Formats.Container.TileEnvelope

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart
open Tiles.Blocks.Restart.Envelope

def main : IO Unit := do
  let tail : Wire.Bits := [true,false,true,true]
  IO.println "count_bits,raw_headers,accepted,invalid,framed,truncated,excluded,overhead"
  for w in [0,1,2,4,8,12,18,32,63] do
    let mut good := 0
    for raw in [:16384] do
      let p := Config.mk (raw%128) (raw/128+1)
      let n := 2^w-1
      let input := Wire.low 14 raw ++ Wire.low w n ++ tail
      let ans := readHead w input
      if p.Valid then
        unless ans == some (p,n,tail) && input == head p w n ++ tail do
          throw <| IO.userError "fields"
        good := good+1
      else if ans.isSome then throw <| IO.userError "unused"
    let mut written := 0
    let mut short := 0
    let mut rejected := 0
    for c in [4,8,64,103] do
      for d in [1,3,8,128] do
        for n in [0,1,3,4,5,12,13,64,75,255] do
          let p := Config.mk c d
          let ts := (List.range n).map fun i => if i%3 == 0 then some (i%2 == 0) else none
          let rs := Prepared.plan c d ts
          match Tiles.Blocks.Restart.Envelope.encode w p ts with
          | none =>
            unless rs.length ≥ 2^w do throw <| IO.userError "overflow"
            rejected := rejected+1
          | some wire =>
            unless wire.length == 14+w+(Tiles.Blocks.Restart.wire c d rs).length &&
                Tiles.Blocks.Restart.Envelope.decode w (wire++tail) == some (ts,tail) do
              throw <| IO.userError "round trip"
            written := written+1
            unless (Tiles.Blocks.Restart.Envelope.decode w wire.dropLast).isNone do throw <| IO.userError "partial"
            short := short+1
    IO.println s!"{w},16384,{good},{16384-good},{written},{short},{rejected},{14+w}"
