import RCompress.Formats.Zstd.Joint.HeaderMargins

open RCompress Zstd Zstd.Joined.Stored

def main : IO Unit := do
  IO.println "meter,horizon,points,negative,ties,positive,largest_abs,nonzero_witness"
  let starts := [0,1,30,31,32,126,127,128,4095,4096,32510,32512]
  for (c,id) in [litMeter false,litMeter true,seqMeter].zipIdx do
    for h in [0,1,4,31,128,4096] do
      let mut neg := 0
      let mut ties := 0
      let mut pos := 0
      let mut largest := 0
      let mut late := 0
      for x in starts do
        for y in starts do
          let m := c.margin x y h
          let all := (List.range (h+1)).map (c.change x y)
          unless all.max? == some m.value && m.pos ≤ h &&
              c.change x y m.pos == m.value do throw <| IO.userError "attainment"
          if m.value < 0 then neg := neg+1
          else if m.value == 0 then ties := ties+1
          else pos := pos+1
          if m.pos != 0 then late := late+1
          largest := max largest m.value.natAbs
      IO.println s!"{id},{h},{starts.length^2},{neg},{ties},{pos},{largest},{late}"
