import RCompress.Experiments.PriceCorrection
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid

namespace PFixStudy

def run (b n : Nat) : IO Unit := do
  let profiles := PM.vectors (if n ≤ 4 then 12 else if n ≤ 6 then 7 else 5) n
  let mut wins := 0
  let mut misses := 0
  let mut gap := 0
  let mut mixed := 0
  let mut ordered := 0
  let mut paid := 0
  let mut worst := []
  for xs in profiles do
    let goal := PM.pathCost xs (PM.fast xs b)
    let old := PM.pathCost xs (build b xs)
    let book := Repair.both b xs
    let final := PM.pathCost xs book
    let sorted := xs.mergeSort (· ≥ ·)
    let rank := PM.pathCost sorted (Repair.both b sorted)
    unless PM.area b book == 2^b && goal ≤ final && final ≤ old && goal ≤ rank do
      throw <| IO.userError "bound"
    if final < old then wins := wins+1
    if final > goal then
      misses := misses+1
      if final-goal > gap then
        worst := xs
        gap := final-goal
    if rank > goal then ordered := ordered+1
    if min rank final > goal then mixed := mixed+1
    paid := paid+final-goal
  let word := String.intercalate "-" (worst.map toString)
  IO.println s!"{b},{n},{profiles.length},{wins},{misses},{paid},{gap},{ordered},{mixed},{word}"

end PFixStudy

def main (args : List String) : IO Unit := do
  IO.println "depth,leaves,profiles,improved,misses,gap_total,max_loss,sorted_miss,both_miss,worst"
  for b in [3:6] do
    for n in [3:8] do
      if args.contains "--quick" && n > 4 then continue
      PFixStudy.run b n
  for b in [3:33] do
    let xs := Comb.exampleWeights b
    unless PM.pathCost xs (Repair.both b xs) == PM.pathCost xs (Comb.cheap b) do
      throw <| IO.userError "adverse"
