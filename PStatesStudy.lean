import RCompress.Formats.Container.PaddingMinimum

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,through_extent,prefixes,distinct_codes,pairs,successes,different_from_stress"
  for c in [Convention.main,.ordering] do
    let p : Policy := {profile := {convention := c}}
    for n in [4,7,9,10,31,64,101,102,103,129,256] do
      let all := if n ≤ 10 then (List.range (n+1)).flatMap words else
        (List.range 32).filterMap fun i => Snapshot.load n ((count n-1)*i/31)
      let mut seen : Std.HashSet Nat := {}
      let mut pairs := 0
      let mut passed := 0
      let mut changed := 0
      for ts in all do
        let xs := Group.start c ts
        let some restored := Group.read c xs | throw <| IO.userError "normalized"
        let key := Aggregate.save restored
        unless restored == ts && key < 2^(Aggregate.need n) &&
            Aggregate.read n key == some ts do throw <| IO.userError "rank"
        if xs != initial c ts then changed := changed+1
        seen := seen.insert key
        for us in all do
          let yes := Gaps.Accept p std xs (Trailing.appendix (source us))
          unless yes == (ts == us) do throw <| IO.userError "tail"
          pairs := pairs+1
          if yes then passed := passed+1
      unless seen.size == all.length && (n > 10 || seen.size == Aggregate.offset (n+1)) do
        throw <| IO.userError "population"
      IO.println s!"{c == .ordering},{n},{all.length},{seen.size},{pairs},{passed},{changed}"
