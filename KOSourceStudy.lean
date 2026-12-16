import RCompress.Formats.Zstd.Huffman.Reduction.RetainedCells

open RCompress Zstd.FSE Zstd.Huffman.Alternating Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "log,mass,first_count,symbol,peer_tables,source_slots,states"
  for d in [5,6] do
    for n in [1:9] do
      for x in ([-1,0,1,11] : List Int) do
        let y := Int.ofNat (2^d-n-x.natAbs)
        let all := tables n 3
        for s in [0,1] do
          let mut slots := 0
          for p in all do
            let q := arrange n (count p) 0
            let original := build d (x::y::p)
            let shorter := build d (x::y::q)
            let rows := original.source s
            unless rows == shorter.source s do throw <| IO.userError "index"
            slots := slots+rows.length
          IO.println s!"{d},{n},{x},{s},{all.length},{slots},{2^d}"
