import RCompress.Formats.Brotli.Scalars.CandidateMeet

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  let cells : List Mask := [.reject,.any,.low7 0,.low7 1,.low7 127,.low11 1,.low11 2,
    .low11 129,.low11 2047,.only 1,.only 129,.only 32769,.only 65535]
  IO.println "left,right,output,first,count"
  for (a,i) in cells.zipIdx do
    for (b,j) in cells.zipIdx do
      let c := a.meet b
      let mut count := 0
      for k in [:65536] do
        let p : Parameter := ⟨k%65536,Nat.mod_lt _ (by decide)⟩
        unless decide (c.Allows p) == (decide (a.Allows p) && decide (b.Allows p)) do
          throw <| IO.userError "intersection"
        if c.Allows p then count := count+1
      unless (count == 0) == (c == .reject) do throw <| IO.userError "empty"
      IO.println s!"{i},{j},{c.step},{c.key},{count}"
