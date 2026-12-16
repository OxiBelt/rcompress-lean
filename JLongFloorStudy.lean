import RCompress.Formats.Deflate.Learned.LearnedRunFloor

open RCompress LZ Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "fresh,width,thresholds,carry_strict,occupancy_strict,ties"
  for f in [false,true] do
    for w in [1,2,3,4,5,8,16,32,64,71,128] do
      let mut carry := 0
      let mut lanes := 0
      for k in [:8] do
        let count := Learned.Run.floor f w k
        let explicit := (List.range 72).find? (fun i => decide (Learned.Run.Fits f w k i))
        unless explicit == some count do throw <| IO.userError "ceil"
        let x := Learned.Run.lead f+10*k
        let y := (Learned.Run.size f + k*(9*(w-1))+w-1)/w
        if x > y then carry := carry+1
        if x < y then lanes := lanes+1
      IO.println s!"{f},{w},8,{carry},{lanes},{8-carry-lanes}"
