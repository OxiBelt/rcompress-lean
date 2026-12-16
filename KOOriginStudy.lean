import RCompress.Formats.Zstd.Huffman.Reduction.EarliestOrigin

open RCompress Zstd.Huffman Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "minimum,examined,eligible,saved_vs_high,ties"
  let intervals := List.finRange 241
  for i in [:256] do
    let mut valid := 0
    let mut gain := 0
    let mut ties := 0
    for j in [i:256] do
      let xs := [UInt8.ofNat i,UInt8.ofNat j]
      let a := earliest xs
      let choices := intervals.filter (fun b => xs.all (fun x => decide (Pairs.Inside b x)))
      unless accept xs == !choices.isEmpty do throw <| IO.userError "admission"
      if let some high := choices.getLast? then
        unless choices.head? == some a && (choices.map price).min? == some (price a) do
          throw <| IO.userError "origin"
        valid := valid+1
        gain := gain+price high-price a
        if price high == price a then ties := ties+1
    IO.println s!"{i},{256-i},{valid},{gain},{ties}"
