import RCompress.Formats.Zstd.Joint.PriceContext

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,position,labels,old_pairs,price_box,additional,final_false_accepts"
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
          let test := Box.brute u i x.code y.code
          let same := x.code.state == y.code.state && x.code.bits ≤ y.code.bits
          let cheap := x.code.bits + (x.code.state.late.resolve 0).2 ≤
            y.code.bits + (y.code.state.late.resolve 0).2
          if same then old := old+1
          if test then newer := newer+1
          if !test && cheap && x.code.state.late.done == y.code.state.late.done then short := short+1
          unless (!same || test) && (!test || cheap) do throw <| IO.userError "order"
      IO.println s!"{id},{i},{xs.length},{old},{newer},{newer-old},{short}"
