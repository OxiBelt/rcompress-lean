import RCompress.Algorithms.Checkpoint.Variable.VisibilitySplit

namespace Experiments.NGShapeStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint RCompress.LZ.Checkpoint.Variable

def run : IO Unit := do
  IO.println "seed,reach,residual,sparse,histories,pairs,equal,unequalLengthsYetEqual"
  let alphabet : List Bytes := (List.range 7).flatMap fun n =>
    (List.range (2^n)).map fun j => (List.range n).map (fun i => if j.testBit i then 0 else 1)
  let p := Limits.mk 8 1 8
  for s in [0,1,2,3,4,5,6] do
    let ts := if s == 0 then [Token.lit 77] else [Token.copy s 1]
    let sources := alphabet.filter (fun h => s ≤ h.length)
    for r in [0:9] do
      let c := residual r ts
      let rows := sources.map fun h =>
        let g := canonical r ts h
        (h.length,observe p r h ts,code s r ts g,g)
      let mut equal := 0
      let mut cross := 0
      for (u,a,i,h) in rows do
        for (v,b,j,g) in rows do
          let same := if c ≤ s then i == j else h == g
          unless same == (a == b) do throw <| IO.userError "variable equivalence"
          if same then
            equal := equal+1
            if u != v then cross := cross+1
      IO.println s!"{s},{r},{c},{decide (c≤s)},{rows.length},{rows.length^2},{equal},{cross}"

end Experiments.NGShapeStudy
