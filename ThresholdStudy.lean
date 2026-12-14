import RCompress.Cost.GainFront
import RCompress.Algorithms.EarnCode

open RCompress Marginal Deflate.Splice

namespace ThresholdStudy

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun tail => EditBudget.spectrum.map (·::tail)

structure Candidate where
  path : List Bool
  count : Nat
  gain : Nat
  deriving Inhabited

def alternatives : List Nat → List Candidate
  | [] => [⟨[],0,0⟩]
  | g::xs =>
    let tail := alternatives xs
    tail.map (fun z => ⟨true::z.path,z.count+1,g+z.gain⟩) ++
      tail.map (fun z => ⟨false::z.path,z.count,z.gain⟩)

def oracle : IO Unit := do
  let mut tests := 0
  let mut subsets := 0
  let mut decisions := 0
  for n in [:6] do
    for costs in words n do
      let all := alternatives costs
      subsets := subsets+all.length
      tests := tests+1
      let stats := train costs
      for k in [:n+2] do
        let available := all.filter fun z => z.count ≤ k
        let some maximum := available.maxOn? Candidate.gain | throw <| IO.userError "empty"
        let some first := (available.filter (·.gain == maximum.gain)).minOn? Candidate.count |
          throw <| IO.userError "empty"
        let chosen := solve costs k
        unless chosen == first.path && stats.query k == first.gain &&
            optimum costs k == first.gain && first.count == min k stats.size do
          throw <| IO.userError s!"oracle {costs}, cap {k}"
        decisions := decisions+1
  IO.println s!"{tests} ordered lists, {subsets} subsets, {decisions} stable budget choices"

def demo (label : String) (gains : List Nat) : IO Unit := do
  let b := train gains
  let mut last := 0
  for k in [:b.size+2] do
    let q := b.cut k
    let value := b.query k
    let mask := solve gains k
    unless value == optimum gains k && value == dual q.fee k gains do
      throw <| IO.userError "prices"
    IO.println s!"{label},{gains.length},{k},{q.fee},{q.ties},{mask.count true},{value},{value-last}"
    last := value

def examples : IO Unit := do
  IO.println "workload,boundaries,budget,threshold,tie_capacity,edits,saved,increment"
  demo "ties" [7,0,9,7,7,2,9,4,4,0,1,8]
  for cap in [1,2,3] do
    let gains := (List.range 8).flatMap fun p =>
      (Pad.patterns p).map (fun h => EditBudget.gain p cap h)
    demo s!"cap{cap}" gains

end ThresholdStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then ThresholdStudy.oracle else ThresholdStudy.examples
