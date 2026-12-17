import RCompress.Formats.Shared.Search.Trade.MapReservations

namespace Experiments.MACellsStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let fs := families (jobs d.transforms)
  IO.println "base,words,families,active,reservedBits,measuredBits,postedFloor,postedPeak"
  for n in [4:25] do
    let b := Shared.Search.band d n
    let mut reserved := 0
    let mut used := 0
    let mut live := 0
    for f in fs do
      if f.extent n == 0 then continue
      let table := b.compile f
      let limit := reserve b.size f n
      unless wordBits table ≤ limit do throw <| IO.userError "projected"
      reserved := reserved+limit
      used := used+wordBits table
      live := live+1
    let alt := postBits (List.replicate 255 (0,42))
    let high := postBits (consecutive 255)
    unless alt == 100 && high == 25*slots 255 do throw <| IO.userError "posts"
    IO.println s!"{n},{b.size},{fs.length},{live},{reserved},{used},{alt},{high}"

end Experiments.MACellsStudy
