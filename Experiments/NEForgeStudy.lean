import RCompress.Algorithms.Seeds.IndexedSeed

namespace Experiments.NEForgeStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,source,reads,zeroSlots,reused"
  for w in [0,1,16,31,256,4096,32768] do
    for n in [0,1,w/2,w-1,w,w+1,3*w+1] do
      let a := (List.range n).toArray.map (fun i => (37*i+i/179+47).toUInt8)
      let q := build w a
      unless q == fixed w a && q.cells == slots w a && q.used == min w n do
        throw <| IO.userError "indexed seed"
      let reuse := decide (w = n)
      IO.println s!"{w},{n},{if reuse then 0 else min w n},{w-n},{reuse}"

end Experiments.NEForgeStudy
