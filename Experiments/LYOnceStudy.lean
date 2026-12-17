import RCompress.Formats.Shared.Search.Share.FixedClassCharge

namespace Experiments.LYOnceStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  let js := jobs s.transforms
  let fs := families js
  IO.println "length,population,active,projections,directRows,sharedRows,chargedBytes"
  for n in [4:25] do
    let w := (band s.dict n).size
    let active := fun j : Job => if j.shape.family.extent n > 0 then 1 else 0
    let direct := fee active js
    let unique := (fs.filter fun f => f.extent n > 0).length
    let price := fun j : Job => w*j.shape.family.extent n
    let before := fee price js
    let after := (fs.map fun f => fee price (members js f)).sum
    unless before == after && (fs.map (fun f => (members js f).length)).sum == js.length do
      throw <| IO.userError "charges"
    IO.println s!"{n},{w},{direct},{unique},{w*direct},{w*unique},{after}"

end Experiments.LYOnceStudy
