import RCompress.Formats.Gzip.AlignedSubfields

open RCompress Wire.Observation Wire.Observation.Phase Gzip Gzip.Subfields

def main : IO Unit := do
  IO.println "width,nonempty,lowest,upper_mean,upper_peak,span,span_sum"
  for w in [1,2,3,4,5,6,7,8,9,10,11,12,16,32,64,128,256,1024,4096,65535] do
    let mut totalCount := 0
    let mut low := 0
    let mut high := 0
    let mut peak := 0
    if w ≤ 12 then
      for b in [1:4096] do
        let sites := (List.range 12).filter b.testBit
        let k := (pull w 0 sites).length
        let mut s := 0
        let mut hi := 0
        for p in [:w] do
          let m := ((sites.map (lineAt w p)).eraseDups).length
          if m < k || 2*k < m then throw <| IO.userError "point"
          s := s+m
          hi := max hi m
        if s < k*w || (2*w-1)*k < s then throw <| IO.userError "average"
        if s == k*w then low := low+1
        if s == (2*w-1)*k then high := high+1
        if hi == 2*k then peak := peak+1
        totalCount := totalCount+1
    let mut spanSize := 0
    let mut sum := 0
    if 8 ≤ w then
      let bs := (bytes (Examples.span w)).toArray
      let some value := estimate w bs | throw <| IO.userError "estimate"
      unless bs.size == w && Meter.price w bs == some 1 && Meter.lines (lineAt w 0) bs == some 1 &&
          Meter.lines (lineAt w 1) bs == some 2 && value == 2*w-1 do
        throw <| IO.userError "sharp"
      spanSize := bs.size
      sum := value
    IO.println s!"{w},{totalCount},{low},{high},{peak},{spanSize},{sum}"
