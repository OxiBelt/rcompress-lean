import RCompress.Formats.Deflate.XWindowModel

open RCompress Deflate Deflate.Describe Transpose

namespace XWindowStudy

def test (label : String) (rows : List (List Nat)) (prev : List Nat) : IO Unit := do
  let mut active := 0
  let mut remote := 0
  let mut localHits := 0
  let mut costs := 0
  let mut biggest := 0
  for (xs,z) in rows.zipIdx do
    let m := {Cases.testMarket (prev++xs) (Cases.rates z) with start := prev.length}
    let mut cut := 0
    let charges := exceptions m xs xs.length
    unless charges ≤ 2*xs.length do throw <| IO.userError "bound"
    costs := costs+charges
    biggest := max biggest charges
    for (v,j) in xs.zipIdx do
      let edge := m.cut j v
      unless cut ≤ edge && edge ≤ j do throw <| IO.userError "cut"
      cut := edge
      for i in [:j] do
        let u := xs[i]!
        if u == 0 || u == v || v == 0 then continue
        active := active+1
        if i < edge then
          unless m.price ⟨i,j,u,v⟩ == m.directed i u v + m.directed j v u do
            throw <| IO.userError "far"
          remote := remote+1
        else
          unless i ∈ m.fringe j v do throw <| IO.userError "near"
          localHits := localHits+1
  IO.println s!"{label},{rows.length},{active},{remote},{localHits},{costs},{biggest}"

end XWindowStudy

def main : IO Unit := do
  IO.println "input,cases,legal,far,near,fringe,peak"
  for n in [:8] do
    XWindowStudy.test s!"ordinary-{n}" (Cases.grid n) []
    XWindowStudy.test s!"boundary-{n}" (Cases.grid n) [1,2,2]
  XWindowStudy.test "long-run" [Cases.window 284] []
  XWindowStudy.test "uniform" [List.replicate 286 8] []
  XWindowStudy.test "dense" [Dynamic.dense.literals] []
