import RCompress.Formats.Container.DirectoryChoice

open RCompress RCompress.Container RCompress.Container.Placement RCompress.Container.Placement.Variants

def main : IO Unit := do
  IO.println "template,accepted,minimum,spellings_tried,matching_proposals,longer_matches"
  for (label,t) in samples do
    let best := write t
    let mut tested := 0
    let mut matched := 0
    let mut longer := 0
    let mut minimum := 0
    for size in [0:128] do
      for mask in [0:16] do
        let xs := spell mask (shifted t size)
        tested := tested+1
        if xs.length == size && hit t xs then
          if matched == 0 then minimum := size
          matched := matched+1
          if size > minimum then longer := longer+1
    match best with
    | none =>
      unless matched == 0 && ["cross","repeat","invalid"].contains label do
        throw <| IO.userError s!"rejected {label}"
    | some bytes =>
      unless hit t bytes && bytes.length == minimum && solve t == minimum && matched > 0 do
        throw <| IO.userError s!"accepted {label}"
    IO.println s!"{label},{best.isSome},{minimum},{tested},{matched},{longer}"
