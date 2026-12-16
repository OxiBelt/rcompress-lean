import RCompress.Formats.Brotli.Scalars.ResidueFamily

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "family,step,first,accepted,last,minimum"
  let cells : List Mask := [.reject,.any,.low7 0,.low7 127,.low11 0,.low11 2047,
    .only 0,.only 32768,.only 65535]
  for (row,i) in cells.zipIdx do
    let mut count := 0
    let mut last := 65536
    let mut low := 65536
    for k in [:65536] do
      let p : Parameter := ⟨k%65536,Nat.mod_lt _ (by decide)⟩
      if row.Allows p then
        count := count+1
        last := k
        low := min low k
    unless (row == .reject && count == 0) ||
        (row.step > 0 && low == row.first.val && count*row.step == 65536) do
      throw <| IO.userError "family"
    IO.println s!"{i},{row.step},{row.key},{count},{last},{low}"
