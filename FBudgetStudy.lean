import RCompress.Formats.Deflate.JointBudget

open RCompress LZ LZ.Wave Deflate Deflate.JointFixed

namespace FBudgetStudy

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let h : Bytes := []
  let r := Request.full h v 31 w cap
  let paths := (LZ.enumerate limits h v).filter (fun ts => Rebase.required ts ≤ cap)
  let prices := paths.map fun ts => ((Packed.block 64 ts).length,
    (Direct.plan w (Shortcut.program cap ts)).length)
  let mut feasible := 0
  let mut total := 0
  let mut reduced := 0
  let mut prior := v.length*2+10
  for b in [:v.length+2] do
    let want := ((prices.filter (fun z => z.2 ≤ b)).map Prod.fst).min?
    let hit := early r .span b
    unless hit.map List.length == want && hit.isSome == decide (v.length ≤ b*w) &&
        hit == compress r .span b do throw <| IO.userError "budget"
    if let some wire := hit then
      unless inflate v.length wire == some v && wire.length ≤ prior do throw <| IO.userError "raw"
      if feasible > 0 && wire.length < prior then reduced := reduced+1
      feasible := feasible+1
      total := total+wire.length
      prior := wire.length
  IO.println s!"{id},{w},{cap},{v.length+2},{feasible},{total},{reduced}"

end FBudgetStudy

def main : IO Unit := do
  IO.println "case,width,cap,queries,feasible,total_bytes,strict_improvements"
  let data : List Bytes :=
    [[],[3],[0,1,0,1,0],[0,0,0,1,0,0,0],Joint.Standalone.bytes,
     [0,1,0,1,0,1,1,0,1,0],List.replicate 9 255]
  for (v,id) in data.zipIdx do
    for w in [1,2,3,4,5,8] do
      for c in [0,1,3,6,32768] do FBudgetStudy.test v id w c
