import RCompress.Formats.Zstd.Reverse.SingleChoice

open RCompress LZ Zstd Backward Backward.Search

def main : IO Unit := do
  IO.println "n,samples,one_copy,assignments,repeat_assignments"
  for n in [4:16] do
    let mut samples := 0
    let mut one := 0
    let mut assignmentsCount := 0
    let mut aliasesUsed := 0
    for i in [1:n-2] do
      for k in [3:n-i+1] do
        for d in [1:i+1] do
          let ts := (List.replicate i (Token.lit 0)) ++
            [.copy d k] ++ List.replicate (n-i-k) (.lit 1)
          let old := Joined.Stored.body ts
          samples := samples+1
          if (Group.pack (Group.groups 0 ts)).length == 5 then one := one+1
          for (vs,_) in assignments Zstd.initial (asks 0 ts) do
            let packed := serialize ts vs
            unless packed.length == old.length do throw <| IO.userError "one command"
            assignmentsCount := assignmentsCount+1
            if vs != [d+3] then aliasesUsed := aliasesUsed+1
    unless samples == one do throw <| IO.userError "size"
    IO.println s!"{n},{samples},{one},{assignmentsCount},{aliasesUsed}"
