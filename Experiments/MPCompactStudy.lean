import RCompress.Formats.Brotli.Snapshots.Order.ShortBound

namespace Experiments.MPCompactStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "labels,pages,goal,cells,peak,limit,total,matched"
  for n in [:9] do
    for b in [0,1,5,16,63] do
      let earlier := (List.range b).map fun i => OrderDP.members n ((i*i*7+11*i+1)%2^n)
      let f := Family.mk earlier (OrderDP.members n (13%2^n))
      for (goal,name) in [(Aim.sum,"sum"),(.body,"body"),(.two,"two")] do
        let reward := f.target n goal
        let peak := ((List.range (2^n)).map reward).foldl max 0
        let quick := OrderDP.packed.optimize n reward
        let ref := solution n reward
        unless quick == ref && peak < 5*f.pages && f.Room do throw <| IO.userError "packed"
        IO.println s!"{n},{f.pages},{name},{2^n},{peak},{5*f.pages-1},{ref.total},{quick == ref}"

end Experiments.MPCompactStudy
