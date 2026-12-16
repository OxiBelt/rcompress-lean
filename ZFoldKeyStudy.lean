import RCompress.Formats.Zstd.Joint.CountFold

open RCompress Zstd Zstd.Joined.Stored Compact Layout

def main : IO Unit := do
  IO.println "literals,contexts,max_shift,max_slot,quota,large_shifts,at_limit"
  for n in [0,1,32,33,127,128,2048,4095,4096,33534,33535,33536,33537,65536,131069] do
    let mut trials := 0
    let mut largest := 0
    let mut used := 0
    let mut big := 0
    let mut full := 0
    for c in [1:(131072-n)/3+1] do
      let h := 131072-n-3*c
      for i in [0,h/2,h] do
        let a := Kind.sequences.code (i/3) c
        let q := fold i a
        unless q < quota n && unroll i q == a && (n ≤ 33536 || q < 128) do
          throw <| IO.userError "gap"
        largest := max largest (a.getD 0)
        used := max used q
        if q ≥ 128 then big := big+1
        if q+1 == quota n then full := full+1
        trials := trials+1
    IO.println s!"{n},{trials},{largest},{used},{quota n},{big},{full}"
