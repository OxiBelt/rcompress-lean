import RCompress.Formats.Deflate.Coupled.CommandBarrier

import RCompress.Experiments.SmallTrees
open RCompress Deflate Deflate.Dynamic Wire PrefixCode

def script (n : Nat) := List.replicate n (Dynamic.Run.mk 1 0)
def main : IO Unit := do
  let m := Short.table .one
  IO.println "first_long,second_long,ones_before,ones_between,lit,charge"
  for a in [117:139] do
    let b := 255-a
    for i in [:4] do
      for j in [:4-i] do
        let rs := script i ++ [⟨18,a-11⟩] ++ script j ++ [⟨18,b-11⟩] ++ script (3-i-j)
        let code := Script.write m rs
        let some (v,[]) := readWidths m.alphabet none 258 code
          | throw <| IO.userError "run"
        let support := (List.range 256).filter (fun k => 0 < width v k)
        unless code.length == 19 do throw <| IO.userError "charge"
        if 0 < width v 256 && 0 < width v 257 && support.length == 1 then
          IO.println s!"{a},{b},{i},{j},{support.headD 256},{code.length}"
