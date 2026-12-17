import RCompress.Algorithms.Checkpoint.Variable.DirectPacket

namespace Experiments.NGPacketStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "window,reach,attempted,short,plain,sentinel,allocated"
  for w in [1,2,4,8,16,64,128] do
    let p := Limits.mk w 1 258
    for r in ([0,1,w/2,w,w+1] : List Nat).eraseDups do
      let mut short := 0
      let mut plain := 0
      let mut tagged := 0
      let mut allocated := 0
      for n in [0:w+2] do
        let h := (List.range n).map (fun i => (31*i+n).toUInt8)
        for d in ([0,1,w/4,w/2,w-1,w] : List Nat).eraseDups do
          let ts := if d == 0 then [] else [Token.copy d 1]
          let z := emit r ts d h
          let result := fetch r ts d z
          unless z.body.length == cells r ts d do throw <| IO.userError "body length"
          allocated := allocated+z.body.length
          match result with
          | none =>
            unless n < d do throw <| IO.userError "false rejection"
            short := short+1
          | some g =>
            unless d ≤ n && observe p r g ts == observe p r h ts do
              throw <| IO.userError "bad restore"
            if z.tagged then tagged := tagged+1 else plain := plain+1
      IO.println s!"{w},{r},{short+plain+tagged},{short},{plain},{tagged},{allocated}"

end Experiments.NGPacketStudy
