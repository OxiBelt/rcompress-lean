import RCompress.Cost.EndpointRuns

open RCompress Deflate Deflate.Describe Deflate.Describe.Number

namespace DZCacheStudy

def run (n : Nat) : IO Unit := do
  let mut profiles : Std.HashSet (List (Option Nat)) := {}
  let mut ends : Std.HashSet (Option Nat × Option Nat) := {}
  let mut cold : Std.HashSet (Option Nat) := {}
  let mut top : Std.HashSet (Option Nat) := {}
  let mut dead := 0
  let mut peak := 0
  for r in [:8] do
    for s in [:8] do
      for d in [:8] do
        let pair := Cache.record r s d n
        let prices := Cache.grid r s d n
        let target := (List.range 8).map (Cache.ask r s d n)
        let y := pair.read 7
        unless prices == target do throw <| IO.userError "price"
        profiles := profiles.insert prices
        ends := ends.insert (pair.cold,y)
        cold := cold.insert pair.cold
        top := top.insert y
        if pair.cold.isNone then dead := dead+1
        peak := max peak (pair.cold.getD 0)
  unless profiles.size == ends.size do throw <| IO.userError "partition"
  IO.println s!"{n},{profiles.size},{cold.size},{top.size},{dead},{peak}"

end DZCacheStudy

def main (args : List String) : IO Unit := do
  IO.println "length,distinct,disabled_only,seven_only,disabled_infeasible,max_price"
  for n in [:319] do
    if !args.contains "--quick" || [0,1,2,3,4,6,10,11,17,30,31,32,138,139,141,148,278,318].contains n then
      DZCacheStudy.run n
