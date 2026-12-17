import RCompress.Algorithms.Seeds.EndSlice

namespace Experiments.NEClipStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "source,limits,pairs,liveAtMost,badAddressChecks"
  let limits := [0,1,3,7,16,31,256,512,4096,32768,65536]
  for size in [0,1,2,3,5,31,257,4095,4096,32768,32769,100000] do
    let a := ((List.range size).map (fun i => (i*71+i/256).toUInt8)).toArray
    let mut peak := 0
    for w in limits do
      let short := recent w a
      unless short.toList == retain w a.toList && short[short.size]? == none do
        throw <| IO.userError "suffix extraction"
      peak := max peak short.size
      for u in limits do
        unless recent u short == recent (min u w) a do
          throw <| IO.userError "successive boundaries"
    IO.println s!"{size},{limits.length},{limits.length^2},{peak},{limits.length}"

end Experiments.NEClipStudy
