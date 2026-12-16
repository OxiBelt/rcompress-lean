import RCompress.Formats.Deflate.Coupled.WindowFeasibility

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "minimum,paired,feasible,single_origin,maximum_count"
  for i in [:256] do
    let mut valid := 0
    let mut unique := 0
    let mut hi := 0
    for j in [i:256] do
      let x := UInt8.ofNat i
      let y := UInt8.ofNat j
      let s := bounds [x,y]
      unless s == (bounds [x]).meet (bounds [y]) do throw <| IO.userError "merge"
      let n := s.hi.val+1-s.lo.val
      unless decide (n > 0) == decide (j-i ≤ 14) && n ≤ 15 do throw <| IO.userError "extent"
      if n > 0 then valid := valid+1
      if n == 1 then unique := unique+1
      hi := max hi n
    IO.println s!"{i},{256-i},{valid},{unique},{hi}"
