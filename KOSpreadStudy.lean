import RCompress.Formats.Zstd.Huffman.Reduction.SpreadProjection

open RCompress Zstd.FSE Zstd.Huffman.Reduction

def main : IO Unit := do
  IO.println "log,residual,kept,reference,changed_slots"
  for log in [5,6] do
    for n in [1:11] do
      let x := Int.ofNat (2^log-n-7)
      let baseline := symbols log [x,7,Int.ofNat n]
      let ids := List.range (2^log)
      for r in [:n+1] do
        let explicit := x::7::arrange n r 0
        let table := symbols log explicit
        let different := ids.countP (fun i =>
          (baseline[i]?.map visible) != (table[i]?.map visible))
        for k in [:r+1] do
          let v := symbols log (x::7::arrange n r k)
          unless v.map visible == table.map visible do throw <| IO.userError "projection"
        unless r > 0 || different == 0 do throw <| IO.userError "mass"
        IO.println s!"{log},{n},{r},0,{different}"
