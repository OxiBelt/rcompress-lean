import RCompress.Formats.Container.TileRegister

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  IO.println "extent,cases,accepted,rank_bits,old_counts_fit,largest_live_count"
  for n in List.range 21 ++ List.range' 96 13 do
    let total := count n
    let probes := min total 256
    let mut accepted := 0
    let mut highest := 0
    for j in [0:probes] do
      let value := (total-1)*j/(probes-1)
      let xs := (decode n value).reverse
      match Register.save xs with
      | none =>
        unless n > 103 do throw <| IO.userError "early"
      | some q =>
        let window := Register.lag n
        unless n ≤ 103 && q.extent == n && q.value.toNat == value &&
            q.counts.a.toNat == window.here && q.counts.b.toNat == window.one &&
            q.counts.c.toNat == window.two && q.counts.d.toNat == total &&
            Snapshot.load n q.value.toNat == some xs do throw <| IO.userError "bit width"
        accepted := accepted+1
        highest := max highest q.counts.d.toNat
    let bits := if total == 1 then 0 else (total-1).log2+1
    IO.println s!"{n},{probes},{accepted},{bits},{decide ((state n).three < 2^64)},{highest}"
