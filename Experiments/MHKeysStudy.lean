import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Masks.WordKeys

namespace Experiments.MHKeysStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def toy (i : Nat) : Words :=
  ⟨1::List.replicate 27 0,List.replicate 8 (UInt8.ofNat i)⟩

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "custom,slots,bytes,defaultKeys,excessAliases,differentTransform"
  for n in [0,1,2,31,32,63,64] do
    let t : Tables := {
      words := (List.range n).map toy
      recipes := [Search.Length.Saturated.bank] }
    let l := library s t
    let mut seen := 0
    let mut changes := 0
    for i in [:256] do
      let b := Binding.mk (UInt8.ofNat i) 0
      let a := {b with ops := 1}
      let x := l.dict b
      let y := l.dict a
      unless l.count == n+1 && l.key b == min n i && l.key a == l.key b &&
          l.fetch (l.key b) == x.words && x.words == y.words do
        throw <| IO.userError "source"
      if l.key b == n then seen := seen+1
      if x.transforms.size != y.transforms.size then changes := changes+1
    IO.println s!"{n},{l.count},256,{seen},{seen-1},{changes}"

end Experiments.MHKeysStudy
