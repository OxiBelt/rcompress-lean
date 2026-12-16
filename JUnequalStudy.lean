import RCompress.Formats.Deflate.Learned.LearnedPriceDip

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  let seed := [Token.lit 0,.copy 1 4,.copy 2 4] ++ List.replicate 6 (.copy 3 4) ++
    (List.range 23).map (fun i => Token.lit (UInt8.ofNat (i+1)))
  let b := Skyline.FarChoice.studyBook
  unless (trained seed).fields == b.fields do throw <| IO.userError "header"
  IO.println "distance,price,bits,bytes,issues,frontier"
  let r := Skyline.FarChoice.request
  let bestSet := byteOracle b r
  for d in [1,2,3] do
    let ts := [Token.copy d 4]
    let raw := b.raw ts
    let issues := Direct.Period.cost 2 3 ts
    unless readStream .complete 32768 r.history 4 raw == some (r.source,[]) do
      throw <| IO.userError "spelling"
    let hit := bestSet.contains (raw.length,issues)
    IO.println s!"{d},{Skyline.fee b.books d},{b.bitCount ts},{raw.length},{issues},{hit}"
