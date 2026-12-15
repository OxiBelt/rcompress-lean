import RCompress.Formats.Container.TileCutRegister

open RCompress RCompress.Container Tiles Tiles.Aggregate

def main : IO Unit := do
  let build := Anchors.lookup 12 12 (Anchors.materialize 12 12)
  IO.println "ordering_bit,extent,examples,bytes,restarts,header,waiting,complete,rejected"
  for c in [Convention.main,.ordering] do
    for n in List.range 12 ++ [20,48,64,96,99,100,101,102,103,104,106] do
      let total := count n
      let probes := min total 33
      let mut visits := 0
      let mut header := 0
      let mut waiting := 0
      let mut complete := 0
      let mut dead := 0
      for j in [:probes] do
        let bytes := initial c (decode n ((total-1)*j/(probes-1))).reverse
        let mut live := some (Packets.start c)
        let mut key := Cut.freeze live
        for b in bytes do
          unless Cut.reopen build c key == live && Cut.reopen Register.seed c key == live do
            throw <| IO.userError "resume"
          match live with
          | some (.header ..) => header := header+1
          | some (.stream _ .ready) => complete := complete+1
          | some _ => waiting := waiting+1
          | none => dead := dead+1
          visits := visits+1
          key := Cut.push build c key [b]
          live := live.bind (fun x => Packets.step x b)
          unless Cut.freeze live == key do throw <| IO.userError "transition"
        unless Cut.endCode build c key == Aggregate.encode c bytes do
          throw <| IO.userError "finish"
      IO.println s!"{c == .ordering},{n},{probes},{9+n},{visits},{header},{waiting},{complete},{dead}"
    let first := Cut.catalogue.count+1
    for i in [0,1,9,10,10+Aggregate.offset 104-1,10+Aggregate.offset 104,
        first-1,first,first+1,2^66-1] do
      let key := BitVec.ofNat 66 i
      let x := Cut.reopen build c key
      if i == 0 || first ≤ i then
        unless x.isNone do throw <| IO.userError "invalid"
      else
        unless x.isSome && Cut.freeze x == key do throw <| IO.userError "canonical"
