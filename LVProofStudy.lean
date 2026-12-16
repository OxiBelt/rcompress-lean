import RCompress.Formats.Brotli.Reference.EarliestAttained

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Example

def main : IO Unit := do
  let d := ordinaryMax+1
  let wide := Singleton.enumerate true d
  let old := Singleton.enumerate false d
  IO.println "postfix,direct,identifier,extra,price,bytes,minimum"
  let mut opt := 100
  for (cfg,i) in wide do
    let chosen := Choice.mk extendedWindow cfg i
    let n := (chosen.write 4 wanted.length).length
    unless n ≥ 14 do throw <| IO.userError "minimum"
    opt := min opt n
    IO.println s!"{cfg.1.val},{chosen.machine.direct},{i.code},{i.extra},{chosen.price},{n},{n == 14}"
  unless old.isEmpty && opt == 14 do throw <| IO.userError "attainment"
