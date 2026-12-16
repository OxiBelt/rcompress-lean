import RCompress.Formats.Zstd.Huffman.Reduction.PrefixCost

open RCompress Zstd FSE Huffman.Alternating Huffman.Reduction

def main : IO Unit := do
  IO.println "log,first,second,eligible_tails,head_bits,changed_tail_bits,saved_bytes"
  for d in [5,6] do
    let mass := 2^d
    for x in [-1,0,1,7,15,21] do
      for y in [-1,1,2,8] do
        let n := room mass x y
        let alts := tables n 3
        let mut changed := 0
        let mut saved := 0
        for ps in alts do
          let r := count ps
          let qs := ((List.range (r+1)).map (arrange n r)).minOn
            (fun u => (putCounts n u).length) (by simp)
          let left := (Description.mk d (x::y::ps)).bytes.length
          let right := (Description.mk d (x::y::qs)).bytes.length
          unless right ≤ left && (putCounts mass (x::y::ps)).length ==
              prefixFee mass x y + (putCounts n ps).length do throw <| IO.userError "head"
          if (putCounts n ps).length > (putCounts n qs).length then changed := changed+1
          saved := saved+(left-right)
        IO.println s!"{d},{x},{y},{alts.length},{prefixFee mass x y},{changed},{saved}"
