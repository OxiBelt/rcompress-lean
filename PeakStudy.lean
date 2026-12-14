import RCompress.Cost.PeakExample
open RCompress SeriesCost

namespace PeakStudy

def expand : List (List Bill) → List Bill
  | [] => [⟨0,0⟩]
  | opts :: rows =>
    let tail := expand rows
    opts.flatMap fun p => tail.map fun q =>
      Bill.mk (p.bytes+q.bytes) (if p.peak < q.peak then q.peak else p.peak)

def front (all : List Bill) := all.eraseDups.filter fun a =>
  !all.any fun b => a != b && b.bytes ≤ a.bytes && b.peak ≤ a.peak

def eqset (a b : List Bill) :=
  a.length == b.length && a.all (fun x => b.contains x)

def roundUp (w : Nat) := (w+3)/4*4

def common : List (List Bill) := [[]] ++ ((List.range 8).map fun i =>
  [⟨5+i%2,i+1⟩,⟨2,roundUp (i+1)⟩])

def arbitrary : List (List Bill) := [[],[⟨0,0⟩],[⟨3,1⟩,⟨3,1⟩],
    [⟨5,2⟩,⟨3,3⟩,⟨1,7⟩],[⟨6,4⟩,⟨7,5⟩,⟨1,6⟩],
    [⟨8,0⟩,⟨4,9⟩],[⟨1,1⟩,⟨0,2⟩]] ++ splitExample

def evaluate (label : String) (choices : List (List Bill)) (safe : Bool) : IO Unit := do
  let mut rows := [[]]
  for n in [:5] do
    let mut generated := 0
    let mut points := 0
    let mut fails := 0
    let mut largest := 0
    let mut offers := 0
    let mut pairs := 0
    for options in rows do
      let all := expand options
      let expected := front all
      let actual := SeriesCost.points id options
      let two := SeriesCost.pair id roundUp options
      unless eqset expected actual do throw <| IO.userError "wrong frontier"
      if !eqset expected two then
        if safe then throw <| IO.userError "pair"
        fails := fails+1
      generated := generated+all.length
      points := points+expected.length
      largest := max largest expected.length
      let m := options.flatten.length
      offers := offers+m*(m+1)
      pairs := pairs+3*m
    IO.println s!"{label},{n},{rows.length},{generated},{points},{largest},{fails},{offers},{pairs}"
    if n < 4 then rows := choices.flatMap fun a => rows.map fun r => a::r

end PeakStudy

def main : IO Unit := do
  IO.println "family,rows,instances,plans,points,max_points,pair_misses,all_bound,pair_bound"
  PeakStudy.evaluate "common" PeakStudy.common true
  PeakStudy.evaluate "arbitrary" PeakStudy.arbitrary false
