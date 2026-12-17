import RCompress.Formats.Shared.Search.UniqueCoreLength

namespace Experiments.LXExtentStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  IO.println "opcode,affixBytes,targets,compatible,positive,empty,maxLengths"
  for id in [:23] do
    let some a := sharedAction id 0 | throw <| IO.userError "action"
    for k in [0,1,2,8,255,510] do
      let t : Transform := ⟨List.replicate (k/2) 1,a,List.replicate (k-k/2) 2⟩
      let c := (classify t).1
      let mut hits := 0
      let mut positive := 0
      let mut empty := 0
      let mut peak := 0
      let caps := (List.range' 4 28).map fun n =>
        (n,(t.run (List.replicate n 240)).length)
      for m in [:542] do
        let q := route c m
        let ns := (List.range' 4 28).filter fun n => decide (q.accepts n)
        unless ns == (caps.filterMap fun (n,u) => if u == m then some n else none) do
          throw <| IO.userError "length"
        peak := max peak ns.length
        if !ns.isEmpty then
          hits := hits+1
          if m == k then empty := empty+ns.length else positive := positive+ns.length
      IO.println s!"{id},{k},542,{hits},{positive},{empty},{peak}"

end Experiments.LXExtentStudy
