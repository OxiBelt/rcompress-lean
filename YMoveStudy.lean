import RCompress.Formats.Zstd.Reverse.ChoiceTally

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "length,assignments,prefixes,tallies,saved_bits,largest_saving"
  for n in [:10] do
    let mut assignments := 0
    let mut count := 0
    let mut total := 0
    let mut biggest := 0
    for k in [:2^n] do
      let v := (List.range n).map (fun j => UInt8.ofNat (k/2^j%2))
      for ts in LZ.enumerate Group.limits [] v do
        let raw := Joined.account ts
        for (vs,_) in Zstd.assignments Zstd.initial (asks 0 ts) do
          let xs := Backward.fill ts vs
          let now := Backward.account xs
          unless now.1 == raw.1 && now.2 ≤ raw.2 do throw <| IO.userError "fields"
          assignments := assignments+1
          total := total + (raw.2-now.2)
          biggest := max biggest (raw.2-now.2)
          for p in [0,1,31,32,4096,65535] do
            let scalar := Quotient.tally (commands p xs)
            unless scalar == Backward.finish p xs do throw <| IO.userError "tally"
            count := count+1
    IO.println s!"{n},{assignments},6,{count},{total},{biggest}"
