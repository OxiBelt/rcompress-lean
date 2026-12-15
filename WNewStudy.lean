import RCompress.Algorithms.Waves.HistoryFrontier

open RCompress LZ LZ.Wave Rebase.History

namespace WNewStudy

def test (r id : Nat) (ts : List Token) (peak : Bool) : IO Unit := do
  let menu := Profile.menu r
  let g := Profile.pair peak
  let w := 2^r
  let mut old := []
  let mut seen := []
  let mut dropped := 0
  let mut repeats := 0
  let mut survivors := 0
  let mut adjacent := 0
  let mut archive := 0
  let ks := Rebase.Bounds.keys w 128 ts
  for c in ks do
    let now := rows g ts menu c
    let fresh := novel old now
    let all := now.map Label.price
    unless (fresh.map Label.price) == all.filter (fun x => !seen.contains x) do
      throw <| IO.userError "prior"
    adjacent := adjacent+old.length*now.length
    archive := archive+seen.length*now.length
    for x in old do
      if !all.contains x.price then
        unless all.any (fun y => g.test y x.price) do throw <| IO.userError "dominance"
        dropped := dropped+1
    repeats := repeats+now.length-fresh.length
    survivors := survivors+fresh.length
    seen := (fresh.map Label.price)++seen
    old := now
  IO.println s!"{w},{id},{peak},{ks.length},{survivors},{repeats},{dropped},{adjacent},{archive}"

end WNewStudy

def main : IO Unit := do
  IO.println "width,case,peak,classes,new_prices,duplicates,dropped,adjacent_pairs,archive_pairs"
  let inputs : List (List Token) :=
    [[],[.lit 2],[.copy 1 48],[.copy 2 35,.copy 3 26],
     [.lit 7,.copy 4 26,.copy 1 32,.lit 1,.copy 5 18],
     [.copy 3 32,.copy 7 19,.copy 5 64]]
  for r in [1:6] do
    for (ts,id) in inputs.zipIdx do
      for peak in [true,false] do WNewStudy.test r id ts peak
