import RCompress.Formats.Zstd.Huffman.Pairs.LaneEncoder

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "origin,literals,per_lane,final_lane,jump,wire,extra"
  for a in ([0,1,48,113,114,240] : List Origin) do
    for n in [6,7,8,9,10,11,12,13,14,15,16,17,255,256,257,1023,1024,1025] do
      let xs := (List.range n).map (fun i => restore a ((i+5*i/9)%16))
      let v := parallelWire a xs
      let b := Pairs.book a
      unless v == writeFour b.alphabet xs && readFour b.alphabet n v == some xs &&
          v.take 6 == jump n && v.length == fourSize n do throw <| IO.userError "split"
      IO.println s!"{a.val},{n},{chunk n},{lastCount n},{width n},{v.length},{v.length-(forward a xs).length}"
