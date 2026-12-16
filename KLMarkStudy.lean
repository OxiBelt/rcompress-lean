import RCompress.Formats.Zstd.Huffman.Pairs.MarkerPositions

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "literals,stream_bytes,first,second,third,last,flag_tests"
  for n in [6,7,8,9,10,11,12,13,31,32,33,127,256,1024,4095,4096,65535,131071,131072] do
    let input := (List.range n).map (fun i => restore 46 ((i*7+i/8)%16))
    let raw := (parallelWire 46 input).toArray
    let ids := [end1 n,end2 n,end3 n,end4 n]
    unless ids.eraseDups.length == 4 && ids.all (fun i => 6 ≤ i && i < raw.size) &&
        flags n (fun i => raw[i]?.getD 0) do throw <| IO.userError "offset"
    for i in ids do
      let bad := raw.modify i (fun _ => 0)
      unless !flags n (fun j => bad[j]?.getD 0) do throw <| IO.userError "zero"
    IO.println s!"{n},{raw.size},{end1 n},{end2 n},{end3 n},{end4 n},4"
