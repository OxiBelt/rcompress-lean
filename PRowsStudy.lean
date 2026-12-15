import RCompress.Algorithms.Waves.DirectRows

open RCompress LZ LZ.Wave Joint

namespace PRowsStudy

def test (v : Bytes) (id depth : Nat) : IO Unit := do
  let h : Bytes := [0,1,0,1]
  let a := Graph.indexed ⟨8,3,8⟩ (h++v).toArray 3 depth
  let g := StateExample.tariff
  let mut calls := 0
  let mut initial := 0
  let mut terminal := 0
  let mut generated := 0
  for w in [1,3,5,8] do
    for cap in [0,1,3,8] do
      let rows := solved g a w cap h.length
      let other := tree g a w cap v.length h.length
      unless rows == other do throw <| IO.userError "depth"
      let got := finish g rows
      let raw := Oracle.raw g (paths a h.length) w cap
      let want := Oracle.pareto raw
      unless got.length == want.length && want.all (got.map Solution.price).contains &&
        got.all (fun x => x.run w cap h == some v) do throw <| IO.userError "coverage"
      initial := initial+rows.length
      terminal := terminal+got.length
      generated := generated+raw.length
      calls := calls+1
  IO.println s!"{id},{depth},{calls},{initial},{terminal},{generated}"

end PRowsStudy

def main : IO Unit := do
  IO.println "case,depth,controls,initial_rows,solutions,oracle_product"
  let data : List Bytes := [[],[1],[1,0,1,0,1],[1,1,0,1,0],[0,0,0,0,0],[1,1,1,1,1]]
  for (v,id) in data.zipIdx do
    for depth in [0,1,2,8] do PRowsStudy.test v id depth
