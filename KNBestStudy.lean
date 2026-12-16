import RCompress.Formats.Deflate.Coupled.NibbleOptimal

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  let roots := (List.finRange 242).map (fun a => observe a 8)
  IO.println "origin,root_value,bucket,probes,collision_witness"
  let mut total := 0
  for a in List.finRange 242 do
    let c := adaptive.cost a
    let m := observe a 8
    let bucket := roots.count m
    unless c == (if bucket == 1 then 1 else 2) do throw <| IO.userError "suboptimal"
    if c == 2 && (partner a == a || observe (partner a) 8 != m) then
      throw <| IO.userError "missing collision"
    let peer := if c == 1 then "-" else toString (partner a).val
    total := total+c
    IO.println s!"{a.val},{m},{bucket},{c},{peer}"
  unless total == 463 do throw <| IO.userError "total"
