import RCompress.Formats.Deflate.Coupled.NibbleDecode

open RCompress Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,window,history,limit,cases,hits,accepted,rejected"
  for a in ([0,2,3,45,48,123,141,149,230,241] : List Window) do
    let h := Packed.direct a
    let hdr := h.take 8
    for w in [0,1,256,32768] do
      let old : Bytes := [7,8,9,10,11].take (w%6)
      for k in [0,1,2,4] do
        let cases := [[],[3,0],[1,0,0,255,255],hdr,h,h++[fuse 15 10],
          h++[fuse 0 15,5],h++[fuse 0 1],h++[fuse 1 2,fuse 15 0,42],
          h++[fuse 1 2,fuse 3 4,fuse 15 9]]
        let mut hits := 0
        let mut yes := 0
        for bs in cases do
          let reference := readStream .complete w old k bs
          for mode in [Probe.Mode.all,.two,.biased] do
            unless Deflate.Coupled.Nibble.read mode w old k bs == reference do
              throw <| IO.userError "whole stream"
          if (Probe.gate .two bs).isSome then hits := hits+1
          if reference.isSome then yes := yes+1
        IO.println s!"{a.val},{w},{old.length},{k},{cases.length},{hits},{yes},{cases.length-yes}"
