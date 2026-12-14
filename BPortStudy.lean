import RCompress.Experiments.BookPair
import RCompress.Formats.Brotli.FlatDirect

open RCompress Wire Brotli Bridge

namespace BPortStudy

def suffixBits := [true,false,true,true,false]

def oracle (n m : Nat) (xs : Bits) : Bool :=
  match (prefixCode n).run xs with
  | none => false
  | some (c,_) => (List.range n).all fun i => i < m || !active c i

def check (n m : Nat) (wire : Bits) : IO (Option (Recipe × Nat)) := do
  let got := (describe n m).run wire
  unless got.isSome == oracle n m wire do throw <| IO.userError "admission"
  let some ((c,plan),r) := got | return none
  let target := plan.emit m
  let some (dst,rest) := (prefixCode m).run (target ++ suffixBits)
    | throw <| IO.userError "target"
  let some ((_,inv),tail) := (describe m n).run (target ++ suffixBits)
    | throw <| IO.userError "reverse"
  unless plan == inv && inv.emit n ++ r == wire && rest == suffixBits &&
      tail == suffixBits && (List.range (max n m)).all (fun i =>
        active c i == active dst i && (!active c i || c.word i == dst.word i)) do
    throw <| IO.userError "book"
  return some (plan,r.length)

def row (a : Layout) (b : Bool) : IO Unit := do
  let n := a.count b
  let m := a.count (!b)
  let ordinary := a.count false
  let mut good := 0
  let mut bad := 0
  let mut simpleSlots := 0
  let mut source := 0
  let mut changed := 0
  let mut same := 0
  let mut high := 0
  let mut naive := 0
  let mut cases := #[]
  for order in [[ordinary-1,0,7,2],[2,7,0,ordinary-1],[0,n-1,3,4]] do
    for k in [1:5] do
      for skew in (if k == 4 then [false,true] else [false]) do
        cases := cases.push (Recipe.short (order.take k) skew |>.emit n)
  for d in [1:11] do
    cases := cases.push (Run.FlatCost.packed d)
  cases := cases.push (low 2 1 ++ simpleBits n [1,1] false)
  for xs in cases do
    let v ← check n m (xs ++ suffixBits)
    let short ← check n m (xs.take (xs.length-1))
    if short.isSome then throw <| IO.userError "unexpected shorter parse"
    if let some (plan,r) := v then
      unless r == suffixBits.length do throw <| IO.userError "length"
      let out := plan.emit m
      let diff := (max xs.length out.length) - (min xs.length out.length)
      unless diff == plan.slots * a.extra do throw <| IO.userError "price"
      source := source + xs.length
      changed := changed + out.length
      simpleSlots := simpleSlots + plan.slots
      good := good+1
      if xs == out then same := same+1
      if (prefixCode m).run (xs ++ suffixBits) |>.any (fun (_,r) => r == suffixBits) then
        naive := naive+1
    else
      bad := bad+1
      if ((prefixCode n).run (xs ++ suffixBits)).isSome then high := high+1
  IO.println s!"{a.post},{a.unit},{b},{n},{m},{a.extra},{good},{bad},{high},{simpleSlots},{source},{changed},{same},{naive}"

end BPortStudy

def main : IO Unit := do
  IO.println "post,unit,large,source,target,delta,accepted,rejected,over,slots,old_bits,new_bits,identical,unmodified_boundary"
  for p in [:4] do
    for q in [:16] do
      for b in [false,true] do
        BPortStudy.row ⟨p,q⟩ b
