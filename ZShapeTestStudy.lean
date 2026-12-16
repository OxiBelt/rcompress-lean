import RCompress.Formats.Zstd.Joint.FeasiblePrices

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,position,labels,price_box,feasible,additional,different_status"
  let cases : List Bytes := [List.replicate 9 0,
    (List.range 12).map (fun i => UInt8.ofNat (i%3)),
    (List.range 13).map (fun i => UInt8.ofNat ((i+i/4)%2))]
  for (v,id) in cases.zipIdx do
    let r : Joined.Request := ⟨v,13,3,4,24⟩
    let n := v.length
    let u := Alphabet.single v
    let tab := (Compact.selector r).build (n+1) (n+1)
    for i in [:n+1] do
      let xs := (tab.read [] (i+1)).take 10
      let mut old := 0
      let mut newer := 0
      let mut short := 0
      for x in xs do
        for y in xs do
          let test := Compact.Context.brute u i x.code y.code
          let same := Box.check u i x.code y.code
          if same then old := old+1
          if test then newer := newer+1
          if test && x.code.state.late.done != y.code.state.late.done then short := short+1
          unless (!same || test) && (i ≥ 4 || test == decide (Compact.Context.terminal u i x.code ≤ Compact.Context.terminal u i y.code)) do throw <| IO.userError "order"
      IO.println s!"{id},{i},{xs.length},{old},{newer},{newer-old},{short}"
