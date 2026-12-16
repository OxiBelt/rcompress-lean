import RCompress.Formats.Zstd.Reverse.ChoiceComplete

open RCompress LZ Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "initial,n,paths,expected,recovered,dead_initial"
  let data : List Bytes := [[],[1],List.replicate 8 0,
    (List.range 11).map (fun i => UInt8.ofNat (i%2)),
    (List.range 14).map (fun i => UInt8.ofNat ((i+i/5)%2))]
  for (r,id) in [Zstd.initial,⟨2,2,1⟩,⟨9,1,7⟩].zipIdx do
    for v in data do
      let n := v.length
      let u := Wave.Alphabet.single v
      let engine := Search.tariff u n r
      let paths := LZ.enumerate Group.limits [] v
      let mut expected := 0
      let mut recovered := 0
      let mut dead := 0
      for ts in paths do
        let forward := (assignments r (asks 0 ts)).map fun (vs,_) => Backward.fill ts vs
        let all := engine.all ts
        let locked := all.filterMap fun z => (engine.close z).map (fun b => (Search.path ts z,b))
        unless (locked.map Prod.fst).eraseDups.length == forward.length &&
            forward.all (fun path => locked.contains (path,Backward.price u path)) do
          throw <| IO.userError "coverage"
        expected := expected+forward.length
        recovered := recovered+locked.length
        dead := dead+all.length-locked.length
      IO.println s!"{id},{n},{paths.length},{expected},{recovered},{dead}"
