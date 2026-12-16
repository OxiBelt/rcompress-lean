import RCompress.Formats.Zstd.Huffman.Pairs.LaneTiming

open RCompress Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "n,width,input,rounds,idle,decoded"
  for n in List.range 41 ++ [62,63,64,65,1023,1024] do
    let xs := (List.range n).map (fun i => restore 167 (i%16))
    let v := forward 167 xs
    for w in [1,2,3,4,7,8,16,32] do
      let rows := stripe w v
      let slack := rows.length*w-v.length
      unless rows.flatten == v && slack < w && rows.all (fun r => r.length ≤ w)
          && striped 167 w n v == some xs do
        throw <| IO.userError "striped"
      IO.println s!"{n},{w},{v.length},{rows.length},{slack},true"
