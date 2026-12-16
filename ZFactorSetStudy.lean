import RCompress.Formats.Zstd.Joint.SharedSamples

open RCompress Zstd Zstd.Joined Stored Compact Box
open Compact.Context

def main : IO Unit := do
  IO.println "prefix,pairs,potential_factor_reads,trial_slots,shared,largest_cache,without_box"
  for i in [3,4,8,31,32,127,4096,65536,131072] do
    let states : List (Nat × Nat × Nat) := [(0,0,0),(31,1,14),(29,126,16),(4095,127,0),
      (4096,32510,24),(60,32511,31)]
    let ledgers := states.map fun (l,c,p) =>
      let late := if c == 0 then Late.raw else .pending 0 1 p (c == 1)
      (⟨⟨i,late,classify true i l c⟩,[],90+l%9⟩ : Box.Ledger)
    let mut trials := 0
    let mut active := 0
    let mut peak := 0
    let mut extra := 0
    for x in ledgers do
      for y in ledgers do
        let ok := reduced true i x y
        let t := cache true i x y
        unless ok == (Compact.Context.accept true i x y && control i t (difference x y)) do throw <| IO.userError "order"
        if !Box.check true i x y && ok then extra := extra+1
        let ls := literalsFor true i x y
        let cs := copiesFor i x
        let ps := trailingFor i x y
        let slots := ls.length*cs.length*ps.length
        let used := t.ls.length+t.cs.length+t.ps.length
        unless used ≤ 81 do throw <| IO.userError "space"
        peak := max peak used
        trials := trials+slots
        active := active+used
    let pairs := ledgers.length^2
    IO.println s!"{i},{pairs},{3*trials},{trials},{active},{peak},{extra}"
