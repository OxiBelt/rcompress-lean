import RCompress.Formats.Deflate.Learned.DistanceCapacity

open RCompress PrefixCode.Dual

def main : IO Unit := do
  IO.println "final_width,profiles,with_extras,min_capacity,fit,minimum_excess"
  for e in [1:6] do
    let mut many := 0
    let mut active := 0
    let mut best := 5*32768
    let mut fits := 0
    for b in [1:3] do
      for c in [1:4] do
        for d in [1:5] do
          let lengths := [1,b,c,d,e]
          many := many+1
          if lengths == [1,2,3,4,5] then continue
          active := active+1
          let price := (lengths.map (slots 15)).sum
          unless price ≥ 2^15 do throw <| IO.userError "capacity"
          best := min best price
          if price ≤ 2^15 then fits := fits+1
    IO.println s!"{e},{many},{active},{best},{fits},{best-2^15}"
