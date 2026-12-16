import RCompress.Formats.Deflate.Learned.DistanceSearch

open RCompress Deflate Deflate.Learned Learned.Explore
def main : IO Unit := do
  IO.println "omitted_price,patterns,one_far,depth_fit,capacity_fit,complete,chosen"
  let sets := omissions 30 3
  for gap in [1:29] do
    let mut near := 0
    let mut short := 0
    let mut cover := 0
    let mut completeCount := 0
    let mut found := false
    for blank in sets do
      if !(blank.contains 28 || blank.contains 29) then continue
      near := near+1
      let ws := attempt blank gap
      unless ws.all (fun w => 0 < w && w ≤ 15) do continue
      short := short+1
      let used := (ws.map (PrefixCode.Dual.slots 15)).sum
      if used > 32768 then continue
      cover := cover+1
      if used == 32768 then
        let widths := assign blank gap
        unless Explore.exact widths do throw <| IO.userError "tree"
        completeCount := completeCount+1
        if widths == Extreme.widths ++ [0] then found := true
    IO.println s!"{gap},{sets.length},{near},{short},{cover},{completeCount},{found}"
