import RCompress.Formats.Zstd.Joint.FeasibleBasis

open RCompress Zstd Zstd.Joined Stored Compact Box
open Compact.Context

def main : IO Unit := do
  IO.println "prefix,pairs,full_triples,trial_slots,legal_trials,worst_slots,without_box"
  for i in [0,1,3,4,7,11,16,24,32] do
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
        unless ok == Compact.Context.brute true i x y do throw <| IO.userError "order"
        if !Box.check true i x y && ok then extra := extra+1
        let ls := literalsFor true i x y
        let cs := copiesFor i x
        let ps := trailingFor i x y
        let slots := ls.length*cs.length*ps.length
        peak := max peak slots
        trials := trials+slots
        for l in ls do
          for c in cs do
            for p in ps do
              if Compact.Context.Active i l c p then active := active+1
    let pairs := ledgers.length^2
    IO.println s!"{i},{pairs},{pairs*(i+1)^2*(i/3+1)},{trials},{active},{peak},{extra}"
