import RCompress.Formats.Zstd.Huffman.Pairs.PairValidity

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "payload_bytes,regenerated,examined,accepted,identical_reencode"
  for k in [:3] do
    for n in [:6] do
      let mut accepted := 0
      let count := 256^k
      for v in [:count] do
        let raw := [UInt8.ofNat v,UInt8.ofNat (v/256)].take k
        if let some xs := Pairs.read 240 n raw then
          unless xs.length == n && xs.all (fun x => x.toNat ≥ 240) &&
              forward 240 xs == raw do throw <| IO.userError "inverse"
          accepted := accepted+1
      IO.println s!"{k},{n},{count},{accepted},{accepted}"
