import RCompress.Formats.Zstd.Reverse.ChoiceFrontier

open RCompress LZ Wave Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "case,cap,at,n,states,requirements,eligible,labels,row_bound"
  let data := [List.replicate 9 (1 : UInt8),(List.range 12).map (fun k => UInt8.ofNat (k%3))]
  for (v,id) in data.zipIdx do
    for cap in [0,3,9] do
      let q : Search.Query := ⟨⟨v,13,3,4,cap⟩,Zstd.initial⟩
      let positions := v.length
      let u := Wave.Alphabet.single v
      let tab := Joint.build q.engine q.task.work.restricted 4 cap positions
      let catalog := Backward.Alphabet.menu (LZ.through cap)
      for i in [:positions+1] do
        let n := positions-i
        let seen := Joint.fetch positions tab i
        let distinct := (seen.map (·.code.state)).eraseDups
        let keys := (distinct.map (·.need)).eraseDups
        let slots := Search.storage u i n 4 cap
        unless keys.length ≤ catalog.length && seen.length ≤ slots &&
            keys.all (fun a => a.any catalog.contains) do
          throw <| IO.userError "space"
        IO.println s!"{id},{cap},{i},{n},{distinct.length},{keys.length},{catalog.length},{seen.length},{slots}"
