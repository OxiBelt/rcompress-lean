import RCompress.Formats.Deflate.Coupled.NibbleLanes

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,lanes,batches,pairs,tail,input_bytes,wire_bytes"
  for a in ([0,1,2,4,15,48,104,133,241] : List Window) do
    for w in [1,2,3,4,8,13,16,32,64] do
      let all := (List.range 225).map (fun i => (restore a (i/15),restore a (i%15)))
      let batches := (List.range ((225+w-1)/w)).map (fun i => (all.drop (i*w)).take w)
      for tail in [[],[restore a 6]] do
        let xs := source all ++ tail
        let raw := batches.flatMap (forward a) ++ payloadBytes a tail
        unless raw == payloadBytes a xs && batches.flatMap (fun ps =>
            backward a (forward a ps)) == all && raw.length == xs.length/2+1 do
          throw <| IO.userError "parallel"
        IO.println s!"{a.val},{w},{batches.length},225,{tail.length},{xs.length},{raw.length}"
