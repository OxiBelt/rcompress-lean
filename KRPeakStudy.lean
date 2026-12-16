import RCompress.Formats.Zstd.Templates.Schedule.Robust.TwoThreats

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "seed,top,maximum,second,countMax,distinct"
  for k in [:65] do
    let f : State → Nat := fun q =>
      match q with
      | none => 0
      | some a => (k*(a.val+23)+(a.val%5)*k*k)%(credit (some a)+1)
    let u := peak f
    let v := second f u
    let alt := (states.filter (· != u)).map f
    unless (states.map f).max? == some (f u) && alt.max? == some v && v ≤ f u do
      throw <| IO.userError "top two"
    let tied := (states.map f).count (f u)
    IO.println s!"{k},{(u.map Fin.val).getD 241},{f u},{v},{tied},{(states.map f).eraseDups.length}"
