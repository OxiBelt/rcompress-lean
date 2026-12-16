import RCompress.Formats.Zstd.Huffman.Reduction.VisibleIndex

open RCompress Zstd Zstd.FSE Zstd.Huffman.Reduction Zstd.Huffman.Alternating
def main : IO Unit := do
  IO.println "log,reserved,tails,tested_cells,other_changes"
  for d in [5,6] do
    let all := tables 8 4
    let x := Int.ofNat (2^d-15)
    for r in [:5] do
      let tails := all.filter (fun p => count p == r)
      let u := build d (x::7::arrange 8 r 0)
      let mut tested := 0
      let mut changed := 0
      for p in tails do
        let t := build d (x::7::p)
        for (v,w) in t.cells.toList.zip u.cells.toList do
          if v.symbol < 2 then
            unless v == w do throw <| IO.userError "transition"
            tested := tested+1
          else if v != w then changed := changed+1
      IO.println s!"{d},{r},{tails.length},{tested},{changed}"
