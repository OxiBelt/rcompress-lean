import RCompress.Formats.Zstd.Joint.HeaderHorizons

open RCompress Zstd Zstd.Joined.Stored

def main : IO Unit := do
  IO.println "meter,horizon,pairs,all_slots,left_slots,peak,current_only_errors"
  let starts := [0,1,28,31,32,126,127,4095,32510,32512]
  for (c,id) in [litMeter false,litMeter true,seqMeter].zipIdx do
    let real := if id = 2 then overhead else (fun n => 8*header (id == 1) n)
    for h in [0,1,4,31,127,4096,32512] do
      let mut probes := 0
      let mut largest := 0
      let mut loses := 0
      for x in starts do
        for y in starts do
          let all := List.range (h+1)
          let a := real y
          let b := real x
          let direct := all.all fun p => decide (a+real (x+p) ≤ b+real (y+p))
          let pts := c.trials x h
          let picked := pts.all fun p => decide (a+c.pay (x+p) ≤ b+c.pay (y+p))
          unless direct == picked && pts.length ≤ 4 do throw <| IO.userError "left jumps"
          probes := probes+pts.length
          largest := max largest pts.length
          if !picked then loses := loses+1
      IO.println s!"{id},{h},{starts.length^2},{starts.length^2*(h+1)},{probes},{largest},{loses}"
