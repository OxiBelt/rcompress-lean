import RCompress.Formats.Shared.Compile
import RCompress.Formats.Shared.Search.DirectScan

namespace Experiments.LWBruteStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "builtin"
  let d := s.dict
  IO.println "base,population,transforms,case,output,matched,oracleCalls,classes"
  for n in [4:25] do
    let b := band d n
    let tables := Shared.Search.compile fewer d n
    let cap := d.capacity n
    for (id,j) in [0,b.size-1,2*b.size+1,cap/2,cap-1,cap].zipIdx do
      let target := (d.get n id).getD (List.replicate (n+14) 0)
      let expected := direct d n target
      unless expected == Shared.Search.search tables target && expected.isSome == (id < cap) do
        throw <| IO.userError "oracle"
      IO.println s!"{n},{b.size},{d.transforms.size},{j},{target.length},{expected.isSome},{trials cap expected},{tables.length}"

end Experiments.LWBruteStudy
