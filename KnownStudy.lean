import RCompress.Algorithms.KnownMachine
import RCompress.Cost.KnownMinimum

open RCompress LZ Deflate Screen Residual

namespace KnownStudy

/-- Split by observable response and the classes of all ten children.
    Return the first stable round and the number of groups reached. -/
def refineTable (p : Nat) : IO (Array Nat × Array Nat) := do
  let mut ids := Array.replicate size 0
  let mut history := #[]
  for depth in [:15] do
    let mut fresh := #[]
    let mut classes : Std.HashMap (Bool × List Nat) Nat := {}
    for i in [:size] do
      if h : i < size then
        let x : Label := ⟨i,h⟩
        let next := (links[i].toList.map fun v => ids[v.val]!)
        let signature := (ask x p,next)
        let j := classes.getD signature classes.size
        classes := classes.insert signature j
        fresh := fresh.push j
    history := history.push classes.size
    if fresh == ids then return (history,fresh)
    ids := fresh
  throw <| IO.userError "no stable partition"

def check (p : Nat) : IO Unit := do
  let (history,partition) ← refineTable p
  let machine := Known.build p
  let mut forward : Std.HashMap Nat Nat := {}
  let mut backward : Std.HashMap Nat Nat := {}
  let mut compared := 0
  let mut retained := 0
  let mut fringe := 0
  for i in [:size] do
    if h : i < size then
      let x : Label := ⟨i,h⟩
      let s := value x
      let tag := Known.encodeAt p s (ready x)
      let ix := partition[i]!
      unless forward.getD ix tag.val == tag.val && backward.getD tag.val ix == ix do
        throw <| IO.userError "partition"
      forward := forward.insert ix tag.val
      backward := backward.insert tag.val ix
      if Known.strong s then retained := retained+1 else fringe := fringe+1
      let word := exampleFor x
      unless machine.ask word == table word p && machine.ask word == quick p word do
        throw <| IO.userError "verdict"
      for k in [:10] do
        let t := letter ⟨k%10,by omega⟩
        let next := machine.tick tag t
        unless next.val == Known.numberAt (value (follow x t)) p &&
            machine.ask (word++[t]) == quick p (word++[t]) do
          throw <| IO.userError "link"
        compared := compared+1
  unless history.back! == Known.width && forward.size == Known.width &&
      backward.size == Known.width do throw <| IO.userError "coverage"
  let sizes := String.intercalate " " (history.toList.map toString)
  IO.println s!"{p},{retained},{fringe},{history.back!},{compared},{sizes}"

end KnownStudy

def main : IO Unit := do
  IO.println "position,strong,weak,classes,connections,refinement"
  for p in [:8] do KnownStudy.check p
