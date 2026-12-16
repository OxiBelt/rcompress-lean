import RCompress.Formats.Zstd.Huffman.Pairs.StreamLayout

open RCompress Zstd.Huffman Zstd.Huffman.Pairs

def main : IO Unit := do
  IO.println "residue,counts,min_n,max_n,extra,empty_last,max_jump"
  for r in [:8] do
    let mut count := 0
    let mut empty := 0
    let mut low := 131073
    let mut high := 0
    let mut maxJump := 0
    for n in [6:131073] do
      if n%8 != r then continue
      let c := chunk n
      let d := n-3*c
      let one := n/2+1
      let four := 6+3*(c/2+1)+(d/2+1)
      unless four == one+overhead r && d ≤ c && 3*c ≤ n && width n ≤ 16385 do
        throw <| IO.userError "layout"
      count := count+1
      if d == 0 then empty := empty+1
      low := min low n
      high := max high n
      maxJump := max maxJump (width n)
    IO.println s!"{r},{count},{low},{high},{overhead r},{empty},{maxJump}"
