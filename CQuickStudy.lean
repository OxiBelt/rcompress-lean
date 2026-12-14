import RCompress.Cost.HintCounter
import RCompress.Formats.Brotli.Builtin

open RCompress Container Container.Access
namespace CQuickStudy

def test (p : Policy) (s : Brotli.Standard) (bs : Bytes) (k : Nat) (brief : Bool) :
    IO (Bool × Bool × Bool) := do
  let a := bs.toArray
  let detailed := allow p.profile brief k a
  let prefixOnly := quick p.profile brief k a
  let expected := extract p s k bs
  unless fast p s brief k a == expected && (!detailed || prefixOnly) do
    throw <| IO.userError "guard"
  if (inspect p.profile bs).isSome && detailed != prefixOnly then
    throw <| IO.userError "layout threshold"
  return (detailed,prefixOnly,expected.isSome)

def grid (s : Brotli.Standard) (brief : Bool) : IO Unit := do
  let mut tested := 0
  let mut accepted := 0
  let mut fastFail := 0
  let mut extra := 0
  let mut later := 0
  for bs in [Examples.early 4,Examples.copiedWrong 4,Footer.Pairs.invalid,
      Store.complete {} [10,11],Builder.emit {} (Experiments.Box.annotated Examples.key)] do
    let mut inputs := (List.range (bs.length+1)).map (fun n => bs.take n)
    for i in [:bs.length] do
      for j in [:8] do inputs := bs.modify i (· ^^^ (1 <<< UInt8.ofNat j))::inputs
    for data in inputs do
      for k in [0,2,55,56] do
        let (full,small,ok) ← test {key := some Examples.key} s data k brief
        tested := tested+1
        if ok then accepted := accepted+1
        else if !small then fastFail := fastFail+1
        else if !full then extra := extra+1
        else later := later+1
  IO.println s!"{brief},{tested},{accepted},{fastFail},{extra},{later}"

end CQuickStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "brief,tests,accepted,early,extra,late"
  for brief in [false,true] do CQuickStudy.grid s brief
