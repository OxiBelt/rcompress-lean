import RCompress.Cost.LiveClass
open RCompress Brotli Resize

namespace BClassStudy

def check (large : Bool) (n : Nat) : IO Unit := do
  let a := Window.mk n large
  let levels := (List.range (if large then 53 else 15)).map (request a)
  let labels := count a
  let mut signatures : Std.HashSet (List Bool) := {}
  let mut pairs := 0
  for i in [:labels] do
    let trace := singleton a i
    let mask := levels.map fun b => trace.all fun s =>
      decide (address 1 a.size s = address 1 b.size s)
    unless inspect a trace == i && mask == levels.map (answers a i) &&
        !signatures.contains mask do throw <| IO.userError "distinction"
    signatures := signatures.insert mask
    let mut constant := true
    for j in [:labels] do
      let m := inspect a (trace ++ singleton a j)
      unless m == max i j do throw <| IO.userError "concatenation"
      constant := constant && m == i
      pairs := pairs+1
    unless constant == decide (i+1 = labels) do throw <| IO.userError "premature stop"
  let width := if labels ≤ 1 then 0 else (labels-1).log2+1
  IO.println s!"{large},{n},{a.size},{signatures.size},{width},{pairs}"

end BClassStudy

def main : IO Unit := do
  IO.println "large,bits,window,classes,state_bits,merges"
  for i in [:15] do BClassStudy.check false (10+i)
  for i in [:53] do BClassStudy.check true (10+i)
