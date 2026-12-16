import RCompress.Formats.Zstd.Templates.EightPrice

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "prior,feasible,reuses,choices,correct"
  for old in [none,some (Pairs.book 0),some (Pairs.book 48),some (Pairs.book 112),some (Pairs.book 240)] do
    let mut hits := 0
    let mut kept := 0
    let mut options := 0
    for i in [0:256:5] do
      for n in [0,1,7,14,15,16] do
        let xs := [UInt8.ofNat i,UInt8.ofNat (min 255 (i+n))]
        let all := (List.finRange 241).filter (fun a => xs.all (fun x => decide (Pairs.Inside a x)))
        let fresh := all.map (fun a => Reduction.bound a)
        let fees := if (previous old xs).isSome then 0::fresh else fresh
        options := options+fees.length
        let p := route old xs
        unless (p.map Plan.overhead) == fees.min? do throw <| IO.userError "optimal"
        if let some q := p then
          hits := hits+1
          if !q.fresh then kept := kept+1
    let label := (old.bind Pairs.identify).map (fun a => toString a.val) |>.getD "-"
    IO.println s!"{label},{hits},{kept},{options},true"
