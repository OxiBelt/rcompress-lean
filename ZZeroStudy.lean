import RCompress.Formats.Zstd.Joint.PrefixWitness

open RCompress LZ Zstd Zstd.Joined.Stored.Compact.Context

def main : IO Unit := do
  IO.println "length,kind,shapes,total_tokens,longest_copy"
  for n in [0,1,3,4,5,8,12,16,24,32] do
    let mut num := 0
    let mut tokens := 0
    let mut maxLen := 0
    for l in [:n+1] do
      for c in [:n/3+1] do
        for p in [:l+1] do
          let z : Totals := ⟨l,c,p⟩
          if !decide (Feasible n z) then continue
          let ts := witness n z
          unless shape ts == z && LZ.decode Group.limits [] ts == some (zeros n) do
            throw <| IO.userError "witness"
          num := num+1
          tokens := tokens+ts.length
          for t in ts do
            if let .copy _ k := t then maxLen := max maxLen k
    IO.println s!"{n},decoded,{num},{tokens},{maxLen}"
  for z in ([⟨1,1,0⟩,⟨2,43690,1⟩,⟨131072,0,131072⟩] : List Totals) do
    let ts := witness 131072 z
    unless shape ts == z && (ts.map Token.size).sum == 131072 do
      throw <| IO.userError "limit"
    let longest := (ts.map fun t => match t with
      | .copy _ k => k
      | .lit _ => 0).max?.getD 0
    IO.println s!"131072,shape,1,{ts.length},{longest}"
