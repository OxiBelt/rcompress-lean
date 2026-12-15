import RCompress.Formats.Gzip.HeaderPending

open RCompress CRC CRC.Binary

def main : IO Unit := do
  unless inverse 256 == decode256 do throw <| IO.userError "matrix"
  IO.println "gap,rank,high_image,direct"
  for k in [1,2] ++ (List.range 256).map (·*256) do
    let r := rank k
    let count := 2^(r-16)
    let direct := if controls.contains k then samples k else 0
    unless 16 ≤ r && r ≤ 32 && (!controls.contains k || count == direct) do
      throw <| IO.userError "rank"
    IO.println s!"{k},{r},{count},{direct}"
  for n in [:2048] do
    let w := BitVec.ofNat 32 (n*2654435761)
    let xs := List.replicate 256 (UInt8.ofNat n)
    let v := lowWord 16 (run w xs ^^^ run 0#32 xs)
    unless recover (pack w v) == w &&
        Header.solveFar [] xs (Header.tag w) (Header.tag (run w xs)) == w do throw <| IO.userError "inverse"
