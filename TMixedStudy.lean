import RCompress.Formats.Container.TileMixed

open RCompress RCompress.Container Tiles Tiles.Aggregate

def main : IO Unit := do
  IO.println "extent,start,stop,samples,fits64,largest_rank,invalid_endpoints"
  for n in [0:104] do
    let total := count n
    let start := offset n
    let stop := offset (n+1)
    let samples := min 9 total
    let mut fits64 := 0
    let mut highest := 0
    for j in [0:samples] do
      let id := j*(total-1)/(samples-1)
      let some ts := Snapshot.load n id | throw <| IO.userError "rank"
      let bytes := initial .main ts
      let some v := Aggregate.encode .main bytes | throw <| IO.userError "save"
      unless v.toNat == start+id && Aggregate.restore .main v == some bytes do
        throw <| IO.userError "inverse"
      if v.toNat < 2^64 then fits64 := fits64+1
      highest := max highest v.toNat
    let mut invalid := 0
    for t in [stop-1,stop,2^65-1] do
      let lane := BitVec.ofNat 65 t
      let output := Aggregate.restore .main lane
      unless output.isSome == (t < offset 104) do throw <| IO.userError "end"
      if output.isNone then invalid := invalid+1
    unless highest+1 == stop do throw <| IO.userError "boundary"
    IO.println s!"{n},{start},{stop},{samples},{fits64},{highest},{invalid}"
