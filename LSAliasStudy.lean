import RCompress.Formats.Brotli.Scalars.AliasCardinality

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "modulus,residue,first,last,aliases,step"
  for m in [1,128,2048,65536,2097152] do
    for raw in [0,1,127,128,2047,2048,32767,32768,65535,2064383,2064384,2097151] do
      let d := raw%m
      let actual := (List.range 65536).filter (fun i => addend i%m == d)
      let row := interval m d
      let found := if Allowed m d then row.values else []
      unless actual == found && actual.length == (if Allowed m d then row.count else 0) do
        throw <| IO.userError "aliases"
      IO.println s!"{m},{d},{actual.head?.getD 65536},{actual.getLast?.getD 65536},{actual.length},{row.step}"
