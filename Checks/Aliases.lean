import Checks.Common

namespace Checks
open RCompress Zstd DP

def identityRow (u : Row) := (u.base,u.labels.map (fun x => (x.state,x.cost,x.rev)))

def aliasSchedules : IO Unit := do
  let mut cases := 0
  let mut multiple := 0
  for a in [:5] do
    for b in [:5] do
      for c in [:5] do
        let r : Repeats := ⟨a,b,c⟩
        for state in envelope r do
          verify "recover envelope" (recover r (route r state) == state)
          verify "copy count" (copies r state == (envelope r).count state)
        for l in [0,1,131071] do
          for d in [:8] do
            let q : Request := ⟨l,d⟩
            let ds := [q,⟨0,1⟩,⟨1,3⟩,⟨0,3⟩,⟨0,1⟩]
            let options := Zstd.aliases r l d
            let row := start r
            let final := identityRow (Zstd.Seq.weighted row ds)
            verify "mask order" (mask r l d == options)
            verify "route final" (identityRow (DP.fast row ds) == final)
            for slots in [false,true] do
              verify "specialized solver" (identityRow (solve slots row ds) == final)
            if 0 < d then
              verify "unique aliases" (decide (Forced r q) == (options.length == 1))
              let u := DP.scan row {} ds
              verify "scan model" (u.maskedFilter 1 + ds.length ≤ u.maskedSlots &&
                u.maskedSlots + 4*ds.length ≤ u.maskedFilter 3 && u.fastBill + 4*ds.length ≤ u.base 3)
              verify "crossover" (decide (u.maskedSlots < u.maskedFilter 2) ==
                decide (u.guards + 8*u.routed < 4*u.writes + 10*u.skipped))
              if options.length == 1 && (step Nat.log2 row q).labels.length > 1 then
                multiple := multiple+1
            cases := cases+1
  verify "duplicate targets exercised" (0 < multiple)
  let src := Group.greedy 32 12
  for xs in [[],Experiments.BlockSwitch.source,List.replicate 773 0,
      (List.range 1000).map fun i => UInt8.ofNat (i/4%3)] do
    for b in [16,31,4096] do
      let baseline := Group.frame (Group.engine src true) b xs
      for algorithm in [Group.routed src,Group.masked false src,Group.masked true src] do
        verify "identical frames" (Group.frame algorithm b xs == baseline)
  IO.println s!"checked {cases} alias traces, {multiple} forced duplicate outputs and tied schedules"

end Checks
