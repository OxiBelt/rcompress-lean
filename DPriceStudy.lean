import RCompress.Experiments.AliasEdges

open RCompress Wire Deflate Deflate.Variant

namespace DPriceStudy

def fill (a b : Nat) : List Nat :=
  let cost := fun w : Nat => if w == 0 then 0 else 2^(15-w)
  let room := 32768-cost a-cost b
  let spare := if room == 32768 then [1,1] else
    (List.range 15).filterMap fun i => if room.testBit i then some (15-i) else none
  List.replicate 256 0 ++ spare ++ List.replicate (28-spare.length) 0 ++ [a,b]

def make (a b : Nat) : Option Dynamic.Books :=
  let ls := fill a b
  if ok : PrefixCode.Fits ls 15 ∧ Dynamic.Legal .complete ls [1] then
    some ⟨ls,[1],ok.1,by decide +kernel⟩
  else none

def trial (a b : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let some books := make a b | throw <| IO.userError "alphabet"
  let standard := Variant.standard books 1
  let other := alternate books 1
  let item : Item := some (.copy 1 258)
  let options := (if b == 0 then [] else [standard]) ++ (if a == 0 then [] else [other])
  let it := pick books item
  unless extension books == a && ordinary books == b do throw <| IO.userError "leaves"
  for bits in options do
    unless read books.ll books.dd bits == some (item,[]) do throw <| IO.userError "read"
  let best := options.minOn? List.length
  if options.isEmpty then return (0,0,0,0)
  unless best == some it && (readItem books.ll books.dd it).isSome == !prefer books do
    throw <| IO.userError "minimum"
  let forced := (b == 0).toNat
  let gain := if b == 0 then 0 else standard.length-it.length
  unless saving books == gain do throw <| IO.userError "cost"
  return (1,forced,(prefer books).toNat,gain)

end DPriceStudy

def main : IO Unit := do
  IO.println "width284,legal_pairs,representable,obligatory,selected,saved_bits"
  for a in [:16] do
    let mut count := 0
    let mut ok := 0
    let mut forced := 0
    let mut use := 0
    let mut gain := 0
    for b in [:16] do
      if a == 1 && b == 1 then
        unless (DPriceStudy.make a b).isNone do throw <| IO.userError "no terminator"
        continue
      let (x,y,z,d) ← DPriceStudy.trial a b
      count := count+1
      ok := ok+x
      forced := forced+y
      use := use+z
      gain := gain+d
    IO.println s!"{a},{count},{ok},{forced},{use},{gain}"
