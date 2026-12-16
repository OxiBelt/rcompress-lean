import RCompress.Formats.Zstd.Huffman.Alternating.AlternatingGap

open RCompress Wire Zstd Zstd.FSE Zstd.Huffman

def replay (t : Table) (pre : List Nat) (i j extra : Nat) : Option (Nat × Nat × Bits) :=
  pre.reverse.foldlM (fun (a,b,bs) x => do
    let (k,z) ← t.linear x b
    return (k,a,z++bs)) (i,j,List.replicate extra true)

def main : IO Unit := do
  IO.println "log,mass0,updates,pairs,canonical,min_bits,max_bits,bit_ties"
  for d in [5,6] do
    for m in [1,3,5,8,15,16,17,23,29,31] do
      let t := build d [Int.ofNat m,Int.ofNat (2^d-m)]
      let pre := [0,1,1,0,1,0,0,1,1,0,0]
      let ws := pre++[0,1]
      let some (p,q,ref) := encodeDual t ws | throw <| IO.userError "writer"
      let mut best := 1000
      let mut worst := 0
      let mut pairs := 0
      let mut ties := 0
      for i in t.source 0 do
        let w := t.cells[i]!.interval.width
        if w == 0 then continue
        for j in t.source 1 do
          pairs := pairs+1
          for e in [0,w-1].eraseDups do
            let some (a,b,bits) := replay t pre i j e | throw <| IO.userError "transition"
            unless decodeDual t a b ws.length bits == some ws &&
                ref.length+penalty p a+penalty q b ≤ bits.length &&
                bits.length+penalty a p+penalty b q ≤ ref.length+1+d do
              throw <| IO.userError "dual comparison"
            best := min best bits.length
            worst := max worst bits.length
            if bits.length == ref.length then ties := ties+1
      unless best == ref.length do throw <| IO.userError "optimal"
      IO.println s!"{d},{m},{pre.length},{pairs},{ref.length},{best},{worst},{ties}"
