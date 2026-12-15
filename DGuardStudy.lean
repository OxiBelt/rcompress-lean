import RCompress.Formats.Deflate.PriceStatistics

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse
namespace DGuardStudy

def trial (n : Nat) : IO Unit := do
  let mut ids : Std.HashSet Nat := {}
  let mut atLimit := 0
  let mut maximum := 0
  let count := if n ≤ 16 then 2^n else 1025
  for i in [:count] do
    let xs := if n ≤ 16 then binary n i else
        if i == 1024 then edge 62 else
          (List.range n).map (fun j => if ((i*73+j*61)%1031)%19 < i%20 then 9 else 0)
    let x := stats (batches xs) 9
    let b := x.narrow
    unless xs.length == n && b < 2^30 && Bank.widen b == x && x.charge true ≤ n+1 do
      throw <| IO.userError "packed"
    if x.charge true == n+1 then atLimit := atLimit+1
    maximum := max maximum (x.charge true)
    ids := ids.insert b
  IO.println s!"{n},{count},{ids.size},{maximum},{atLimit}"

end DGuardStudy

def main : IO Unit := do
  IO.println "length,inputs,distinct,max_charge,at_bound"
  for n in List.range 17 ++ [318] do DGuardStudy.trial n
