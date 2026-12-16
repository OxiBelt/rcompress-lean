import RCompress.Formats.Zstd.Joint.PrefixSelector

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,history,width,prices,replaced,edges"
  let data : List Bytes := [[],List.replicate 10 1,
    (List.range 15).map (fun i => UInt8.ofNat (i%4)),
    (List.range 18).map (fun i => UInt8.ofNat ((i+i/3)%2))]
  for (v,id) in data.zipIdx do
    for cap in [0,3,17] do
      for w in [2,4,8] do
        let r : Joined.Request := ⟨v,17,3,w,cap⟩
        let a := Compact.filtered r
        let b := Compact.Context.simple r
        unless a.length == b.length && (a.map Joint.Solution.price).all
            (b.map Joint.Solution.price).contains && b.all (fun x =>
              x.run w r.work.cap [] == some v && (Stored.view x).1 == (Stored.body x.tokens).length) do
          throw <| IO.userError "tariff"
        let left := Compact.selector r
        let right := Compact.Context.selector r
        let mut edges := 0
        for i in [:v.length] do
          unless left.edges i == right.edges i do throw <| IO.userError "edges"
          edges := edges+(left.edges i).length
        let changed := b.countP (fun x => !a.contains x)
        IO.println s!"{id},{cap},{w},{a.length},{changed},{edges}"
