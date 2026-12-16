import RCompress.Formats.Zstd.Reverse.ChoiceCorrect

open RCompress LZ Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "n,parses,partial,accepted,unreachable,wire_bytes"
  for n in [:10] do
    let mut paths := 0
    let mut partials := 0
    let mut good := 0
    let mut bytes := 0
    for k in [:2^n] do
      let v := (List.range n).map (fun j => UInt8.ofNat (k/2^j%2))
      let u := Wave.Alphabet.single v
      let engine := Search.tariff u n Zstd.initial
      for ts in LZ.enumerate Group.limits [] v do
        paths := paths+1
        for z in engine.all ts do
          let xs := Search.path ts z
          unless tokens xs == ts && Backward.tags xs == z.tags && z.state == place u 0 xs &&
              z.bits+16 == charged u xs do throw <| IO.userError "ledger"
          partials := partials+1
          let forward := Backward.run Zstd.initial 0 xs
          unless forward.isSome == (engine.close z).isSome do throw <| IO.userError "history"
          if let some b := engine.close z then
            unless b == Backward.price u xs && (Backward.body xs).length == b/8 do
              throw <| IO.userError "wire"
            good := good+1
            bytes := bytes+b/8
    IO.println s!"{n},{paths},{partials},{good},{partials-good},{bytes}"
