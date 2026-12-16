import RCompress.Formats.Deflate.Coupled.CommandLimits

import RCompress.Experiments.SmallTrees

open RCompress Deflate Deflate.Dynamic Wire
def main : IO Unit := do
  IO.println "fixture,previous,commands,direct,min_repeat,max_nonzero"
  for (c,id) in Short.casesList.zipIdx do
    let m := Short.table c
    for prev in [none,some 0,some 1,some 8] do
      let mut count := 0
      let mut direct := 0
      let mut repeatMin := 139
      let mut nonzeroMax := 0
      for s in [:19] do
        if (m.alphabet.word s).isEmpty then continue
        for e in [:2^(countBits s)] do
          let r : Dynamic.Run := ⟨s,e⟩
          if !decide (r.enabled prev) then continue
          let bs := r.bits m.alphabet
          unless readRun m.alphabet prev bs == some (r,[]) &&
              min 3 r.count ≤ bs.length && (r.count == 1 || r.count ≥ 3) do
            throw <| IO.userError "coverage"
          count := count+1
          if r.count = 1 then direct := direct+1 else repeatMin := min repeatMin r.count
          if r.value prev > 0 then nonzeroMax := max nonzeroMax r.count
      let label := prev.getD 16
      IO.println s!"{id},{label},{count},{direct},{if repeatMin == 139 then 0 else repeatMin},{nonzeroMax}"
