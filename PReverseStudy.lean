import RCompress.Cost.CorrectionBound
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid
namespace PReverseStudy

def run (b n : Nat) : IO Unit := do
  let hist := PM.vectors 4 n
  let mut feasible := 0
  let mut offered := 0
  let mut alternatives := 0
  let mut certified := 0
  let mut exact := 0
  let mut misses := 0
  let mut worst := 0
  for xs in hist do
    let p := price b xs
    if p == 0 then continue
    let old := vector b (p-1) xs
    let debt := PM.area b old-2^b
    let before := PM.pathCost xs old
    let mut lowest : Option Nat := none
    let mut bestAfter : Option Nat := none
    let mut count := 0
    for (d,i) in old.zipIdx do
      for v in [d+1:b+1] do
        let next := old.set i v
        if PM.area b next ≤ 2^b then
          count := count+1
          let fee := PM.pathCost xs next
          let pay := PM.pathCost xs (Repair.finish b next)
          lowest := some (min fee (lowest.getD fee))
          bestAfter := some (min pay (bestAfter.getD pay))
    alternatives := alternatives+count
    offered := offered+n
    let got := Repair.corrected b debt xs old
    unless got.map (PM.pathCost xs) == lowest do throw <| IO.userError "repair"
    if let some chosen := got then
      feasible := feasible+1
      let post := Repair.finish b chosen
      let finalCost := PM.pathCost xs post
      let bound := before + (p*debt + 2^b-1)/2^b
      let target := PM.pathCost xs (PM.fast xs b)
      unless bound ≤ target && target ≤ finalCost && PM.area b post == 2^b do
        throw <| IO.userError "bounds"
      if finalCost == target then exact := exact+1
      if finalCost == bound then certified := certified+1
      if bestAfter != some finalCost then misses := misses+1
      worst := max worst (finalCost-target)
  IO.println s!"{b},{n},{hist.length},{offered},{alternatives},{feasible},{exact},{certified},{misses},{worst}"

end PReverseStudy

def main : IO Unit := do
  IO.println "depth,leaves,profiles,leaf_tests,feasible_edits,repaired,optimal,certified,after_misses,max_loss"
  for b in [2:6] do
    for n in [3:8] do
      if n ≤ 2^b then PReverseStudy.run b n
