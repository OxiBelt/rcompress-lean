import Checks.Common

namespace Checks
open RCompress Brotli Wire PrefixCode

private def header (n : Nat) (ws : List Nat) (price : Nat) : IO Unit := do
  let some out := Run.describe n ws | throw <| IO.userError "Brotli missing code"
  let some reduced := Run.Aux.Factor.header n ws | throw <| IO.userError "factored code"
  verify "factored bit optimum" (reduced.length == out.length)
  let some (alt,[]) := (prefixCode n).run reduced | throw <| IO.userError "reduced acceptance"
  let suffix := [true,false,false,true]
  let some (c,rest) := (prefixCode n).run (out ++ suffix) | throw <| IO.userError "Brotli prefix"
  verify s!"Brotli header size {n} {ws.length} emitted {out.length}" (out.length == price && rest == suffix)
  for i in [:n] do
    let code := word .shorterFirst ws i
    verify "word equality" (c.word i == code && alt.word i == code)
    if width ws i > 0 then
      verify "symbol consumption" (c.symbol.run (code ++ suffix) == some (i,suffix))
  for cut in [:out.length] do
    verify "incomplete code" (((prefixCode n).run (out.take cut)).isNone)

def brotliBooks : IO Unit := do
  header 2 [1,1] 6
  header 256 [1,1] 12
  header 256 ([1,1] ++ List.replicate 254 0) 12
  header 3 [2,1,2] 10
  header 4 [2,2,2,2] 13
  header 4 [3,3,1,2] 13
  header 256 (List.replicate 256 8) 28
  header 1128 (List.replicate 1024 10) 32
  header 1128 (List.replicate 1112 0 ++ List.range' 1 15 ++ [15]) 130
  let some model := Brotli.standard | throw <| IO.userError "Brotli dictionary"
  let label := Narrow.classify model.context (ordinary model) 1
  verify "full profile only" (label (Peak.sample 30 15 10) == .outside [65])
  verify "partial postfix boundary" (label Peak.witness == .decoded [65])
  verify "window exclusion" (label (Peak.sample 31 0 6) == .outside [65])
  verify "bad distance book" (label (Peak.sample 30 10 10) == .refused)
  for xs in [[],[0],[1],[64],[127,126,125],[64,64,64,64],List.range 256 |>.map UInt8.ofNat] do
    let auto := Write.Flat.storedOrFlat xs
    verify "flat automatic" (decompress model xs.length auto == some xs &&
      auto.length ≤ storedSize xs.length)
    if !xs.isEmpty then
      let out := Write.Flat.run xs
      verify "flat buffered" (out == Write.Flat.encode xs && decompress model xs.length out == some xs)
  verify "flat crossover" ((Write.Flat.inspect [64]).width == 8 &&
    (Write.Flat.inspect [64,0,0,0]).width == 7)
  IO.println "Brotli complete header search, fillers, both simple trees and all truncations passed"

end Checks
