import RCompress.Formats.Zstd.Reverse.DeferredPrices

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  IO.println "n,inputs,paths,non_normal,unrealizable,improved,fine,invalid_winners"
  for n in [7:10] do
    let mut all := 0
    let mut bad := 0
    let mut missed := 0
    let mut saved := 0
    let mut rows := 0
    let mut invalid := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      let q := Search.Wire.fresh (Joined.Request.full v 11 4)
      let m := Deferred.machine q
      for ts in LZ.enumerate Group.limits [] v do
        all := all+1
        if Anchor.normal ts then continue
        let price := m.cost ts/8
        let best := (assignments initial (asks 0 ts)).map fun z => Floor.measure ts z.1
        bad := bad+1
        if !best.contains price then missed := missed+1
        if m.cost (Fuse.fold ts)/8 < price then saved := saved+1
      let fine := Deferred.solve q
      rows := rows + fine.length
      invalid := invalid + fine.countP (fun x => !Anchor.normal x.tokens)
    unless saved == bad && invalid == 0 do throw <| IO.userError "improvement"
    IO.println s!"{n},{2^n},{all},{bad},{missed},{saved},{rows},{invalid}"
