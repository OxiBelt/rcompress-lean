import RCompress.Formats.Deflate.Learned.LearnedThreshold

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  let books := [trained [],trained [.lit 0,.lit 1,.copy 1 3],
    trained [.lit 0,.lit 1,.copy 2 4,.copy 4 7],Learned.dense]
  IO.println "case,book,positions,proposals,guarded,tests,guarded_tests"
  let sources : List Bytes := [List.replicate 11 0,(List.range 15).map (fun i => UInt8.ofNat (i%2)),
    [0,1,2,0,1,2,0,1,2,0,0,1,2,1,2,0],[0,0,0,1,0,0,0,0,1]]
  for (v,id) in sources.zipIdx do
    for (b,k) in books.zipIdx do
      let r : Learned.Request := ⟨[0,1,0,1],v,17,4,4,12⟩
      let a := r.work.restricted
      let n := a.input.size
      let read (g : Tariff Unit Unit) := Joint.fetch n (Joint.build g a 4 12 v.length)
      let ra := read (b.tariff r)
      let rb := read (guardTariff b r)
      let mut first := 0
      let mut second := 0
      let mut full := 0
      let mut fewer := 0
      for i in [4:n] do
        let x := Joint.expand (b.tariff r) a 4 12 i ra
        let y := Joint.expand (guardTariff b r) a 4 12 i rb
        let order := Row.order Unit Unit
        let u := order.cost x
        let t := order.cost y
        unless y == x.filter (belowLimit (Reprice.hard v)) && y.length ≤ x.length && t ≤ u do
          throw <| IO.userError "row"
        first := first+x.length
        second := second+y.length
        full := full+u
        fewer := fewer+t
      IO.println s!"{id},{k},{v.length},{first},{second},{full},{fewer}"
