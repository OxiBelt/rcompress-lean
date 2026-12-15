import RCompress.Formats.Container.DirectoryDebt

open RCompress RCompress.Container RCompress.Container.Stream.Debt.Trials

def main : IO Unit := do
  IO.println "resources,prior,rows_after,directory_bytes,accepted,mutations,rejected"
  for n in [1,2,4,8,16,24,32] do
    let ps := pieces n
    for k in [0:n+1] do
      let d := makeDir ps k 12
      let whole := withDir ps k d
      let cs := entries whole
      let pos := endOffset 5 ((ps.take k).map Chunk.make)
      let raw := Frame.put 4 whole
      let some f := Frame.parse raw | throw <| IO.userError "wire"
      unless f.entries == cs && expected cs == d && results cs == (some pos,some pos) do
        throw <| IO.userError s!"directory at {k} of {n}"
      let mut bad := 0
      for v in variations d do
        let zs := entries (withDir ps k v)
        unless results zs == (none,none) do throw <| IO.userError s!"corruption {n}/{k}"
        bad := bad+1
      unless results (entries (whole++[.directory d])) == (none,none) do
        throw <| IO.userError "duplicate"
      let bytes := (Chunk.put (.directory d)).length
      IO.println s!"{n},{k},{n-k},{bytes},true,{bad+1},{bad+1}"
