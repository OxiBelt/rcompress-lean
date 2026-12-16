import RCompress.Formats.Brotli.Scalars.MinimumMemory

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "bits,states,mergedPairs,distinguishable,witnessMax"
  for bits in [15,16,17] do
    let mut bad := 0
    let mut pairs := 0
    let mut hi := 0
    for i in [2^bits:67714] do
      let a := Mask.unpack ⟨i%67714,Nat.mod_lt _ (by decide)⟩
      let b := Mask.unpack ⟨(i%(2^bits))%67714,Nat.mod_lt _ (by decide)⟩
      let labels : List Parameter := [a.first,b.first,0,1,127,129,2048,32768,65535]
      let some p := labels.find? (fun q => decide (a.Allows q) != decide (b.Allows q))
        | throw <| IO.userError "certificate"
      let x := (Mask.only p).before
      let y := (Mask.only p).after
      unless (replay true (a.input++x) (a.target++y)).isSome !=
          (replay true (b.input++x) (b.target++y)).isSome do
        throw <| IO.userError "false alarm"
      pairs := pairs+1
      bad := bad+1
      hi := max hi p.val
    IO.println s!"{bits},{2^bits},{pairs},{bad},{hi}"
