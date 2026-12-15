import RCompress.Algorithms.Waves.PriceCells

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WBitsStudy

def test (menu : List Mode) (name : String) (scale n : Nat) : IO Unit := do
  let xs := (List.range n).map fun i => if i%13 == 0 then Op.byte 7 else Op.back (i%7+1)
  let f : Fee := fun m => if m.width == 0 then 2^100 else scale*(1+m.stages)
  let reference := Roll.estimate menu f xs
  let direct := Roll.Register.estimate menu f xs
  let width := Roll.Register.bits f menu
  unless direct == reference && (n > 5 || direct == (oracle menu f xs).map (bill f)) do
    throw <| IO.userError "price"
  let w := widest menu
  let mut state := start w (Local.depth w) menu
  let mut cache := Roll.Register.begin width w
  let mut sum := 0
  let mut peak := 0
  for x in xs do
    state := Local.step state x
    let gain := cache.delta f state.sizes
    peak := max peak gain
    sum := sum+gain
    cache := cache.issue gain
    unless gain < 2^width && cache.current.toNat == sum%2^width && cache.cache.slots.size == w do
      throw <| IO.userError "residue"
  if let some val := direct then
    unless val == sum do throw <| IO.userError "total"
  IO.println s!"{name},{n},{scale},{w},{width},{w*width},{direct.isSome},{sum},{peak}"

end WBitsStudy

def main : IO Unit := do
  IO.println "menu,length,fee_scale,slots,bits,ring_payload,feasible,total,largest_increment"
  let menus : List (String × List Mode) :=
    [("none",[]),("zero",[⟨0,0⟩]),("one",[⟨1,0⟩]),
      ("mixed",[⟨0,2⟩,⟨8,0⟩,⟨9,2⟩,⟨16,4⟩]),("dyadic",Profile.menu 5)]
  for (name,ms) in menus do
    for n in [0,1,5,16,17,31,33,128,4096,16384] do
      for fee in [0,1,4,31] do WBitsStudy.test ms name fee n
