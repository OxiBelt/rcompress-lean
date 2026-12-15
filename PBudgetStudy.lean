import RCompress.Prefix.DyadicBudget
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid
namespace PBudgetStudy

def subsets : List Nat → List Nat
  | [] => [0]
  | a::as =>
    let tails := subsets as
    tails ++ tails.map (a+·)

def check (n : Nat) : IO Unit := do
  let mut tested := 0
  let mut offered := 0
  let mut full := 0
  let mut partialCases := 0
  let mut worse := 0
  for choices in PM.vectors 6 n do
    let prices := choices.map fun a => if a == 1 then 0 else 2^(a-2)
    let sums := subsets prices
    for room in [:33] do
      let some target := (sums.filter (· ≤ room)).max? | throw <| IO.userError "subsets"
      let picked := Dyadic.solve 5 prices room
      unless picked == room-target &&
          picked == Dyadic.left (prices.mergeSort (· ≥ ·)) room do
        throw <| IO.userError "equivalence"
      tested := tested+1
      offered := offered+sums.length
      if picked == 0 then full := full+1
      if picked > 0 && picked < room then partialCases := partialCases+1
      if picked < Dyadic.left prices room then worse := worse+1
  IO.println s!"{n},{tested},{offered},{full},{partialCases},{worse}"

end PBudgetStudy

def main : IO Unit := do
  IO.println "size,tests,subsets,exact,partial,improved"
  for n in [:6] do PBudgetStudy.check n
  for xs in PM.vectors 5 6 do
    let b := 5
    let p := price b xs
    let room := 2^b-need b p xs
    let ordered := xs.mergeSort (· ≥ ·)
    unless bestGap b (p-1) xs room == (first b ordered).gap do throw <| IO.userError "gap"
