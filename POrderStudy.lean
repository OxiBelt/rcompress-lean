import RCompress.Prefix.DyadicOrder
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid

namespace POrderStudy

def sums : List Nat → List Nat
  | [] => [0]
  | x::xs =>
    let rest := sums xs
    rest ++ rest.map (x+·)

def run (b n : Nat) : IO Unit := do
  let all := PM.vectors 4 n
  let mut saved := 0
  let mut gap := 0
  let mut exact := 0
  let mut work := 0
  let mut better := 0
  let mut worse := 0
  let mut aggressive := 0
  for ws in all do
    let xs := ws.mergeSort (· ≥ ·)
    let p := price b xs
    let cap := 2^b-need b p xs
    let coins := stakes b (p-1) xs
    let choices := sums coins
    let some largest := (choices.filter (· ≤ cap)).max? | throw <| IO.userError "capacity"
    let a := first b xs
    let v := first b ws
    let ref := PM.pathCost ws (PM.fast ws b)
    let before := PM.pathCost ws (build b ws)
    let after := PM.pathCost xs (build b xs)
    unless v.gap ≥ a.gap && a.gap == cap-largest && p == price b ws &&
        (a.gap == 0) == (PM.pathCost xs a.depths == ref) do
      throw <| IO.userError "dominance"
    if a.gap < v.gap then saved := saved+1
    if a.gap == 0 then exact := exact+1
    if after < before then better := better+1
    if after > before then worse := worse+1
    if after == ref then aggressive := aggressive+1
    gap := gap+a.gap
    work := work+choices.length
  IO.println s!"{b},{n},{all.length},{work},{saved},{gap},{exact},{better},{worse},{aggressive}"

end POrderStudy

def main : IO Unit := do
  IO.println "depth,leaves,histograms,subsets,improved_room,remaining,optimal_ties,fill_better,fill_worse,fill_optimal"
  for b in [1:6] do
    for n in [2:8] do
      if n ≤ 2^b then POrderStudy.run b n
