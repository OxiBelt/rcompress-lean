import RCompress.Formats.Shared.Search.Trade.MixedPriceOracle

namespace Experiments.MASmallStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

open Trade.Unsupported

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let raw := Unsupported.file.put
  let ps := Trade.frontier rates tasks
  let mut misses := 0
  for a in [:17] do
    for b in [:17] do
      for c in [:17] do
        if a+b+c == 0 then continue
        let scores := ps.map (fun p => linear a b c p.bill)
        unless scores.min? != some (linear a b c posted) do throw <| IO.userError "weight"
        misses := misses+1
  IO.println "cap,setup,queries,bits,wire,missedWeights"
  let mut baseline := none
  for limit in [0,1,249,250,251,271,272,273,512] do
    let decision := adapt [sample] limit Trade.Bill.work
    let price := measure rates tasks (decision (Shared.Search.band Unsupported.data 4) 4 tasks)
    let some bytes := Share.write decision s false raw sample | throw <| IO.userError "encode"
    unless Shared.decompress s false raw sample.length bytes == some sample &&
        price == (if limit < 250 then plain else if limit < 272 then posted else projected) do
      throw <| IO.userError "policy"
    if let some first := baseline then
      unless bytes == first do throw <| IO.userError "changed"
    baseline := some bytes
    IO.println s!"{limit},{price.setup},{price.work},{price.bits},{bytes.length},{misses}"

end Experiments.MASmallStudy
