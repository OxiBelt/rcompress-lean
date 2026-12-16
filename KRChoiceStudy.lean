import RCompress.Formats.Zstd.Templates.Schedule.Robust.TiedExit

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "seed,top,second,firstLead,lastLead,choice,added,risk"
  for k in [:128] do
    let f : State → Nat := fun s =>
      let a := (s.map Fin.val).getD 241
      if k < 64 then (k*(a+1))%(credit s+1)
      else if a == k then credit s-2 else if a == k+1 then k%6 else 0
    let x := rank f states
    let y := rank f states.reverse
    unless x.decision == y.decision && x.decision == target f &&
        x.limit == y.limit && x.limit == allowance f &&
        x.added == y.added && x.added == extraPrice f do throw <| IO.userError "tie"
    let ids := [x.lead,y.lead,x.decision].map (fun q => (q.map Fin.val).getD 241)
    IO.println s!"{k},{x.height},{x.next},{ids[0]!},{ids[1]!},{ids[2]!},{x.added},{x.limit}"
