import RCompress.Formats.Shared.Search.Share.ActivationOracle

namespace Experiments.LZTestStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

open Shared.Search.Share.Pricing.Witness

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let raw := Witness.file.put
  let some f := Shared.File.read false raw | throw <| IO.userError "parse"
  let some [d] := (f.compile s).order 0 | throw <| IO.userError "binding"
  let js := jobs d.transforms
  let b := Shared.Search.band d 4
  let variants := [Share.Path.scan,.post,.project]
  IO.println "volume,requests,dictionary,setup,credit,activate,keepTie,cost,oracleTies,encoded"
  for k in [:18] do
    let xs := batches Witness.work k
    let pricesNow := prices {} b.size 4 xs
    let t := pricesNow (.moving true)
    let costs := variants.flatMap fun a => variants.map fun c =>
      let sel : Selection := fun j => if j.rows.length == 1 then a else c
      quote pricesNow js sel
    let use := trained {} xs
    let plan := use b 4 js
    let paid := quote pricesNow js plan
    let ix := Share.index use s f
    let mut encoded := 0
    for x in xs do
      let some result := ix.write x | throw <| IO.userError "match"
      unless Shared.decompress s false raw 5 result == some x do throw <| IO.userError "decode"
      encoded := encoded+result.length
    let opened := Share.active plan js
    let retained := Share.active (t.keepTie js) js
    unless costs.min? == some paid && opened == (k == 1 || k > 2) && retained == (k != 0) do
      throw <| IO.userError "menu"
    IO.println s!"{k},{xs.length},{raw.length},{t.setup},{t.gain js},{opened},{retained},{paid},{costs.count paid},{encoded}"

end Experiments.LZTestStudy
