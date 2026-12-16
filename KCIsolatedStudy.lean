import RCompress.Formats.Deflate.Coupled.IsolatedWidth

import RCompress.Experiments.SmallTrees
open RCompress Deflate Deflate.Dynamic Wire

def main : IO Unit := do
  let m := Short.table .one
  IO.println "literal,first,second,unit_bits,tail_bits,commands"
  for i in [117:139] do
    let u : Dynamic.Run := ⟨1,0⟩
    let a : Dynamic.Run := ⟨18,i-11⟩
    let b : Dynamic.Run := ⟨18,255-i-11⟩
    let rs := [a,u,b,u,u]
    let pieces := [a.bits m.alphabet,u.bits m.alphabet,b.bits m.alphabet,
      u.bits m.alphabet,u.bits m.alphabet]
    let bits := Script.write m rs
    let widths := Coupled.pairVector i 257 ++ [1]
    unless bits == pieces.flatten && readWidths m.alphabet none 258 bits == some (widths,[]) do
      throw <| IO.userError "split"
    IO.println s!"{i},{pieces[0]?.getD [] |>.length},{pieces[2]?.getD [] |>.length},2,1,{bits.length}"
