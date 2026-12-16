import RCompress.Formats.Zstd.Joint.ContextLimits

open RCompress Zstd.Joined.Stored Compact.Context Sweep

def main : IO Unit := do
  IO.println "horizon,tables,triples,limits,pairs,credits"
  for i in [0,3,4,7,15,32,64,128] do
    let mut all := 0
    let mut kept := 0
    let mut pairs := 0
    let mut checks := 0
    for seed in [:24] do
      let f (n : Nat) := (List.range n).map fun k =>
        Peak.mk ((k*seed+seed+2*k)%67) ((Int.ofNat ((k+1)*seed%23))-11)
      let t : Table := ⟨f (seed%6),f (seed%4),f (seed%11)⟩
      let ls := Sweep.limits i t
      all := all+t.ls.length*t.cs.length*t.ps.length
      kept := kept+ls.length
      pairs := pairs+ls.length*t.ps.length
      for credit in ([-32,-8,-1,0,1,4,16,32] : List Int) do
        let accept := ls.all fun l => t.ps.all fun p =>
          decide (p.pos < l.pos → l.value+p.value ≤ credit)
        unless accept == Compact.Context.control i t credit do throw <| IO.userError "limits"
        checks := checks+1
    IO.println s!"{i},24,{all},{kept},{pairs},{checks}"
