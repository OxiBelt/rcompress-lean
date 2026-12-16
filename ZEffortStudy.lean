import RCompress.Formats.Zstd.Joint.PendingEffort

open RCompress Zstd Zstd.Joined Pending

namespace ZEffortStudy

def fixtures : List Ledger :=
  [Hybrid.regression,Guard.cheap 23,Guard.cheap 0,Guard.large true 0,
    ⟨.pending 3 2 31 true,[],7⟩,⟨.pending 2 0 23 false,[],8⟩,
    machine.record first,machine.record second,machine.record [],
    ⟨.pending 0 2 131071 false,[],19⟩]

end ZEffortStudy

def main : IO Unit := do
  IO.println "horizon,cutoff,pairs,direct,unsorted,new,old_lost,better,worst"
  let cases := ZEffortStudy.fixtures
  for i in [0,7,16,24,64,72,73,128,511,2048] do
    for k in [0,24,73,100] do
      let mut full := 0
      let mut old := 0
      let mut improved := 0
      let mut misses := 0
      let mut wins := 0
      let mut worst := 0
      for x in cases do
        for y in cases do
          let a := Merge.directCost i x y
          let b := Hybrid.probes i x y
          let c := Merge.effort k i x y
          unless c ≤ min a 73 && Merge.compute k i x y == Pending.test i x y do
            throw <| IO.userError "effort"
          full := full+a
          old := old+b
          improved := improved+c
          worst := max worst c
          if b > a then misses := misses+1
          if c < a then wins := wins+1
      IO.println s!"{i},{k},{cases.length^2},{full},{old},{improved},{misses},{wins},{worst}"
