import Checks.Common

namespace Checks
open RCompress Zstd.Huffman Zstd.Huffman.Dyadic

def banks : IO Unit := do
  let xs := Experiments.Bank.source
  for four in [false,true] do
    let frame := Experiments.Bank.packet four
    verify "hardest book" (frame.length == (if four then 921 else 912) &&
      Zstd.decode Zstd.http xs.length frame == some xs)
  let tail : Bytes := [0,1,42,255]
  for n in [1:256] do
    let short := 2^(n.log2+1)-(n+1)
    let weights := List.replicate short 2 ++ List.replicate (n-short) 1
    verify "balanced book" ((finish weights).isSome && weights.length == n)
    let data := send weights
    verify "direct or compressed" (data.length == 1+budget weights && data.length ≤ 108 &&
      readWeights (data ++ tail) == some (weights,tail))
    if n ≥ 2 then
      let ls := small weights
      let some raw := compressedWeights (describe ls) weights
        | throw <| IO.userError "no compressed candidate"
      verify "exact preview" (raw.length == 1+size ls weights &&
        readWeights (raw ++ tail) == some (weights,tail) && cost ls weights ≤ 791)
  verify "tight tree" ((send hard).length == 108 && cost (small hard) hard == 791 &&
    (send hard).take 8 == [107,80,70,169,170,154,116,3])
  let some word := compressedWeights (describe (bank challenge)) challenge
    | throw <| IO.userError "unrestricted challenge"
  verify "legal weight section with impossible Kraft sum" (word.length == 125 &&
    readWeights (word ++ tail) == some (challenge,tail) && (finish challenge).isNone &&
    cost (bank challenge) challenge == cost (train challenge) challenge &&
    size (train challenge) challenge == 125)
  IO.println "All 255 explicit weight lengths, tight wire bounds and two complete frames passed"

end Checks
