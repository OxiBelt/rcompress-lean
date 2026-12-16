import RCompress.Formats.Zstd.Templates.Schedule.BoundaryPrice

open RCompress Zstd.Templates.Schedule

def main : IO Unit := do
  IO.println "left,right,cuts,worstCarry,worstReset,carryHelped,sharp"
  let options : List Job := [⟨3,8,[]⟩,⟨41,27,[240]⟩,⟨35,30,[0,1]⟩,⟨40,20,[1,240]⟩]
  for i in [1,2,3,7,13] do
    for j in [1,2,5,8,17] do
      let mut pc := 0
      let mut pr := 0
      let mut benefit := 0
      let mut sharp := 0
      for a in options do
        for b in options do
          for s in [none,some 0,some 1,some 240] do
            let l := List.replicate i a
            let r := List.replicate j b
            let target := value s (l++r)
            let prefixCost := value s l
            let carry := prefixCost+value (endAt s l) r
            let reset := prefixCost+value none r
            unless target ≤ carry && carry ≤ reset && reset ≤ target+14 do
              throw <| IO.userError "gap"
            pc := max pc (carry-target)
            pr := max pr (reset-target)
            if carry < reset then benefit := benefit+1
            if carry == target+14 then sharp := sharp+1
      IO.println s!"{i},{j},64,{pc},{pr},{benefit},{sharp}"
