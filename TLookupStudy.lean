import RCompress.Formats.Container.TileLookup

open RCompress RCompress.Container Tiles Tiles.Aggregate

def main : IO Unit := do
  IO.println "extent,cases,reverse_rejects,leading_queries,seed_steps,extra_steps,largest_seed"
  for n in [0:104] do
    let size := count n
    let probes := min size 17
    let mut queries := 0
    let mut advances := 0
    let mut extra := 0
    let mut peak := 0
    for i in [0:probes] do
      let id := offset n+(size-1)*i/(probes-1)
      let v := BitVec.ofNat 65 id
      let some out := Lookup.restore .ordering v | throw <| IO.userError "used"
      unless Aggregate.restore .ordering v == some out && out.length == n+9 &&
          Aggregate.encode .ordering out == some v do throw <| IO.userError "exact"
      if id ≥ 4 then
        let j := Predict.start id
        queries := queries+1
        advances := advances+j
        peak := max peak j
        if j != n then extra := extra+1
    IO.println s!"{n},{probes},{probes*(103-n)},{queries},{advances},{extra},{peak}"
  for bad in [offset 104,offset 104+1,2^65-1] do
    unless (Lookup.restore .main (BitVec.ofNat 65 bad)).isNone do throw <| IO.userError "unused"
