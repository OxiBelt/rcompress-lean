import RCompress.Formats.Zlib.Preset.OptimalSeparator

namespace Experiments.NABestStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "common,window,credit,idEqual,offered,price,refutedShorter,orientation"
  for n in [0,1,15,16,255,256,4095,4096,8192,32767,32768] do
    let t : Bytes := List.replicate n 88
    let a := [1,2,1]++t
    for d in [[2,0,2]++t,[3,2,1]++t] do
      let relation := Preset.compare a d
      for i in [0,4,7] do
        let flags := 32+(31-(256*(16*i+8)+32)%31)%31
        let some (h,[]) := Zlib.Header.read [UInt8.ofNat (16*i+8),UInt8.ofNat flags] |
          throw <| IO.userError "header"
        for k in [0,3] do
          let x := Preset.separate h k a d
          let y := Preset.separate h k d a
          unless x.map List.length == y.map List.length do throw <| IO.userError "asymmetric"
          let raw := relation.first h.window k
          let cost := (raw.map (·+10)).getD 0
          let mut lower := 0
          let mut found := 0
          for b in [:8] do
            let admissible := relation.allows h.window b k
            let absent := cost == 0 || b+10 < cost
            unless absent == admissible do throw <| IO.userError "early"
            if absent then lower := lower+1
          for file in [x,y] do
            if let some r := file then
              let bytes := h.bytes++r
              unless bytes.length == cost && Zlib.decode (some a) k bytes != Zlib.decode (some d) k bytes do
                throw <| IO.userError "separator"
              found := found+1
          IO.println s!"{n},{h.window},{k},{relation.sameId},{x.isSome},{cost},{lower},{found}"

end Experiments.NABestStudy
