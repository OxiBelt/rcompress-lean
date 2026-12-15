import RCompress.Formats.Container.TilePackets

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  IO.println "ordering_bit,extent,histories,splits,partial_tiles,cut_checks,early_refusals"
  for c in [Convention.main,.ordering] do
    for n in List.range 13 ++ [24,48,64,99,100,101,102,103,104] do
      let total := count n
      let probes := min total 33
      let mut splits := 0
      let mut partials := 0
      let mut cuts := 0
      let mut early := 0
      for i in [0:probes] do
        let ts := (decode n ((total-1)*i/(probes-1))).reverse
        let bytes := initial c ts
        let expected := Aggregate.encode c bytes
        unless Packets.packets c (bytes.map (fun b => [b])) == expected do
          throw <| IO.userError "fragmented"
        for j in [:bytes.length+1] do
          let a := bytes.take j
          let rest := bytes.drop j
          let output := Packets.packets c [a,[],rest]
          unless output == expected do throw <| IO.userError "split"
          splits := splits+1
          let mut candidate := a
          if let some (.stream z phase) := Packets.consume c a then
            if phase != .ready then partials := partials+1
            if phase == .ready && z.extent ≥ 100 then
              candidate := a++[3]
              unless (Packets.consume c candidate).isNone do throw <| IO.userError "overfull"
              early := early+1
          unless Packets.parse c candidate == Aggregate.encode c candidate do
            throw <| IO.userError "final"
          cuts := cuts+1
      IO.println s!"{c == .ordering},{n},{probes},{splits},{partials},{cuts},{early}"
