import RCompress.Formats.Zstd.Huffman.Reduction.IncrementalCost

open RCompress Zstd Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "log,zero_mass,origins,repeated_steps,swept_steps,max_bits"
  for d in [5,6] do
    for x in [1,2,7,13,16,17,21,25,30,31] do
      let t := build d [Int.ofNat x,Int.ofNat (2^d-x)]
      let b := prepare t 2
      let line := sweep b
      let mut count := 0
      let mut peak := 0
      for (value,i) in line.zipIdx do
        let some state := value | throw <| IO.userError "support"
        let xs := target i
        unless forecast b xs == value do throw <| IO.userError "estimate"
        count := count+xs.length-2
        peak := max peak state.bill
      unless line.length == 241 && count == 32053 do throw <| IO.userError "steps"
      IO.println s!"{d},{x},{line.length},{count},{(target 240).length-2},{peak}"
