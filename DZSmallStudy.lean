import RCompress.Cost.ExpansionCount
import RCompress.Experiments.SixRows

open RCompress Deflate Deflate.Describe Deflate.Describe.Number

namespace DZSmallStudy

def sample (seed : Bool) (w t : Nat) : IO Unit := do
  let mut tested := 0
  let mut total := 0
  let mut issued := 0
  let mut good := 0
  let mut sixCases := 0
  for n in [:37] do
    let all := (table (fun _ => 1) w seed n).filter (fun c => c.t == t)
    for a in [:8] do
      for r in [:8] do
        for s in [:8] do
          let p := fun i : Nat => if i == w then a else if i == 16 then r else if i == 17 then s else 4
          let active := all.filter (fun z => decide (Legal p w seed n z))
          let goal := (active.map (bill p w)).min?
          let selected := solveAt p w seed n t
          let menu := proposals p w seed n t
          unless menu.length ≤ 6 && selected.map (bill p w) == goal &&
              menu.all (fun c => decide (Legal p w seed n c) && c.t == t) do
            throw <| IO.userError "min"
          tested := tested+1
          total := total+active.length
          issued := issued+menu.length
          if goal.isSome then good := good+1
          if menu.length == 6 then sixCases := sixCases+1
  IO.println s!"{seed},{w},{t},{tested},{good},{total},{issued},{sixCases}"

end DZSmallStudy

def main : IO Unit := do
  IO.println "seed,width,n18,problems,found,tuples,proposals,six"
  for seed in [false,true] do
    for t in [0,1,2] do DZSmallStudy.sample seed 0 t
    DZSmallStudy.sample seed 3 0
