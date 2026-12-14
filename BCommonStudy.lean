import RCompress.Experiments.CommonExamples

open RCompress Brotli Retention Resize Common
namespace BCommonStudy

structure Source where
  old : Nat
  sites : List Site

def samples (d : Nat) : Array Source := Id.run do
  let mut a := #[]
  for i in [10,11,12] do
    let w := size i
    let word (t : Nat) : Site := ⟨w+t,w+d+1⟩
    for ss in [[],[⟨0,d/2⟩],[word 0],[word 1024],[word d],[word (d+1)],
        [word d,word (d+1)],[⟨w+1,w+1⟩,word (d+1)]] do
      a := a.push (Source.mk i ss)
  return a

def oracle (s : Source) (d : Nat) :=
  ((List.range (d+1)).map fun c =>
    (List.range' 10 5).any fun j =>
      s.sites.all fun site =>
        decide (address d (size s.old) site = address (d-c) (size j) site)).toArray

def check (d : Nat) : IO Unit := do
  let inputs := samples d
  let clients := inputs.map fun x => Client.source x.old 14 d x.sites
  let brute := inputs.map fun x => oracle x d
  let mut calls := 0
  let mut feasible := 0
  let mut bad := 0
  let mut blocked := 0
  let mut threshold := 0
  for i in [:clients.size] do
    for j in [:clients.size] do
      let x := clients[i]!
      let y := clients[j]!
      let a := x.test d
      let b := y.test d
      let system := gather d [x,y]
      let normal : Test := ⟨system.last,system.interior,.free⟩
      unless system == reduce d [y,x,x] && system == a.merge b do
        throw <| IO.userError "group"
      let mut high := 0
      for c in [:d+1] do
        let ok := brute[i]![c]! && brute[j]![c]!
        if ok then
          high := c
          feasible := feasible+1
        calls := calls+1
        unless (system.admit c == ok && normal.admit c == ok) do
          throw <| IO.userError "point"
      unless high == system.last do throw <| IO.userError "maximum"
      if high != min a.last b.last then bad := bad+1
      if system.interior == .blocked then
        blocked := blocked+1
        if high > 0 then threshold := threshold+1
  IO.println s!"{d},{clients.size*clients.size},{calls},{feasible},{bad},{blocked},{threshold}"

end BCommonStudy

def main : IO Unit := do
  IO.println "dictionary,pairs,queries,feasible,bad_min,blocked_interior,edge_only"
  for d in [0,16,1023,1024,1025,2048,3072,4096] do
    BCommonStudy.check d
