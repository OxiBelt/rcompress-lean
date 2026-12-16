import RCompress.Formats.Deflate.Coupled.TwoDirect

open RCompress Deflate Deflate.Dynamic Wire

def main : IO Unit := do
  IO.println "zero_bits,previous,one_commands,two_commands,cost"
  for v in [1:8] do
    let fields := [0,0,0,v]
    if ok : PrefixCode.Fits (scatter fields) 7 then
      let m : Metadata := ⟨257,1,fields,ok⟩
      for p in [none,some 0,some 1] do
        let r : Dynamic.Run := ⟨0,0⟩
        let a := r.bits m.alphabet
        let both := a++a
        unless readWidths m.alphabet p 1 a == some ([0],[]) &&
            readWidths m.alphabet p 2 both == some ([0,0],[]) && both.length == 2*v do
          throw <| IO.userError "zero"
        IO.println s!"{v},{p.getD 16},1,2,{both.length}"
