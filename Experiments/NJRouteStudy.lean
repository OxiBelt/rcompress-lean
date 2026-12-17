import RCompress.Formats.Zstd.Catalogue.Allocation.LabelAssignment

namespace Experiments.NJRouteStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "sources,extra,inside,outside,implicitZero"
  for n in [0,1,3,4,9,16,64,128,256] do
    let ids := (List.range n).map (fun i => i*7+1)
    let hot := prioritize (fun i => i%31) ids
    for extra in [0,1,3,8,32] do
      let slots := cheapest ((List.range (n+extra)).map (fun i => i*385+1)).reverse
      let f := pairUp hot slots
      unless hot.map f == slots.take n && (hot.map f).eraseDups.length == n do
        throw <| IO.userError "injection"
      let mut outside := 0
      for j in [0:7*n+7] do
        if !ids.contains j then
          unless f j == j do throw <| IO.userError "foreign key"
          outside := outside+1
      IO.println s!"{n},{extra},{n},{outside},{f 0}"

end Experiments.NJRouteStudy
