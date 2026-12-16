import RCompress.Formats.Zstd.Reverse.MergeEndpoint

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "history,n,selected,with_ties,tied_values,distinct_endpoints"
  for (r,k) in [initial,⟨1,2,2⟩,⟨4,1,3⟩,⟨3,2,1⟩].zipIdx do
    for n in [4:10] do
      let mut total := 0
      let mut tied := 0
      let mut trace := 0
      let mut count := 0
      for i in [:2^n] do
        let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
        let q : Search.Query := ⟨⟨v,7,3,4,8⟩,r⟩
        for x in Search.baseline.solve q do
          let ds := asks 0 x.tokens
          let destination := anchor r ds
          let score := Seq.offsetPrice (offsets (Search.spell x))
          let alt := (assignments r ds).filter (fun z => Seq.offsetPrice z.1 == score)
          unless Search.last q x == destination && alt.all (fun z => z.2 == destination) &&
              score == Seq.offsetPrice (Anchor.predict r ds) do throw <| IO.userError "terminal"
          total := total+1
          if alt.length > 1 then tied := tied+1
          trace := trace+alt.length
          count := count+(alt.map Prod.snd).eraseDups.length
      IO.println s!"{k},{n},{total},{tied},{trace},{count}"
