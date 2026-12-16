import RCompress.Formats.Zstd.Joint.PrepaidMachine

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,n,paths,suffixes,unchanged_cost,changed_cost,max_increase"
  let data : List Bytes := [[],List.replicate 9 1,
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 14).map (fun i => UInt8.ofNat ((i+i/3)%2))]
  for (v,id) in data.zipIdx do
    let n := v.length
    let u := Alphabet.single v
    let old := Compact.tariff u n
    let new := Compact.Context.machine u n
    let paths := LZ.enumerate Group.limits [] v
    let mut same := 0
    let mut changed := 0
    let mut top := 0
    for ts in paths do
      unless old.cost ts == new.cost ts do throw <| IO.userError "root"
      for j in [:ts.length+1] do
        let suffix := ts.drop j
        let x := old.record suffix
        let p := old.cost suffix
        let q := new.cost suffix
        unless x == new.record suffix &&
            q == Stored.amount u (Compact.Context.supply (v.take x.state.prior) suffix) do
          throw <| IO.userError "state"
        if p == q then same := same+1 else changed := changed+1
        top := max top (q-p)
    IO.println s!"{id},{n},{paths.length},{same+changed},{same},{changed},{top}"
