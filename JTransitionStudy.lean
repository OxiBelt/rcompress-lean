import RCompress.Formats.Deflate.Learned.LearnedTransitions

open RCompress Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "slots,first,last,width_count"
  let mut low := 1
  let mut k := 1
  for w in [1:16386] do
    let bound := Skyline.slots w
    unless (bound == 27) == decide (8194 ≤ w) && k ≤ bound do throw <| IO.userError "limit"
    if k < bound then
      IO.println s!"{k},{low},{w-1},{w-low}"
      low := w
      k := bound
  IO.println s!"{k},{low},16385,{16386-low}"
