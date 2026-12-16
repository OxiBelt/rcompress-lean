import RCompress.Formats.Zstd.Reverse.DemandAlphabet

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "alphabet,raw,candidates,unique,nonempty"
  for n in [:9] do
    let ds := List.range' 1 n
    let values := Alphabet.menu ds
    let normalized := values.map fun k => Backward.pack (some k)
    unless values.length == Alphabet.bound n &&
        normalized.all Option.isSome && normalized.eraseDups.length == normalized.length &&
        values.all (fun k => decide (Kinded k.1 k.2)) do throw <| IO.userError "catalog"
    IO.println s!"{n},{4*(n+1)^3},{values.length},{normalized.eraseDups.length},{normalized.countP Option.isSome}"
