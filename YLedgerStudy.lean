import RCompress.Formats.Zstd.Reverse.ChoiceMachine

open RCompress LZ Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "source,length,paths,states,largest_charge"
  let data : List Bytes := [[],[1],List.replicate 8 0,
    (List.range 11).map (fun i => UInt8.ofNat (i%2)),
    (List.range 14).map (fun i => UInt8.ofNat ((i+i/5)%2))]
  for (v,id) in data.zipIdx do
    let mut paths := 0
    let mut states := 0
    let mut high := 0
    let u := Wave.Alphabet.single v
    for ts in LZ.enumerate Group.limits [] v do
      for (vs,_) in Zstd.assignments Zstd.initial (asks 0 ts) do
        let xs := Backward.fill ts vs
        let mut here := place u v.length []
        let mut total := 16
        let mut suffix := []
        for step in xs.reverse do
          let (new,cost) := applyTag u here step
          total := total+cost
          suffix := step::suffix
          unless new == place u (v.length - Backward.Cost.span suffix) suffix &&
              total == charged u suffix do throw <| IO.userError "update"
          here := new
          states := states+1
          high := max high cost
        unless total-16+Search.finish here == Backward.price u xs do
          throw <| IO.userError "closure"
        paths := paths+1
    IO.println s!"{id},{v.length},{paths},{states},{high}"
