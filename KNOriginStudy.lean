import RCompress.Formats.Deflate.Coupled.WindowEndpoints

open RCompress Deflate.Coupled.Nibble
def main : IO Unit := do
  IO.println "minimum,maximum,feasible,lower,upper,left_cost,right_cost,best,oracle"
  let ws := List.finRange 242
  for i in [:256] do
    for j in [i:min 256 (i+15)] do
      let x := UInt8.ofNat i
      let y := UInt8.ofNat j
      let r := bounds [x,y]
      let options := ws.filter (fun a => decide (contains a x ∧ contains a y))
      let oracle := (options.map (fun a => (tier a).bytes)).min?.getD 0
      let chosen := best r
      unless options.contains chosen && (tier chosen).bytes == oracle do
        throw <| IO.userError "minimum"
      IO.println s!"{i},{j},{options.length},{r.lo.val},{r.hi.val},{(tier r.lo).bytes},{(tier r.hi).bytes},{chosen.val},{oracle}"
