import RCompress.Formats.Brotli.Reference.ContextEnvelope

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Context

def main : IO Unit := do
  IO.println "bindings,contexts,unchanged,reordered"
  for n in [1,2,3,4,8,16,31,32,63,64] do
    let pairs := (List.range n).map fun i => Binding.mk (UInt8.ofNat i) 0
    let choices := (List.range 64).map fun i => UInt8.ofNat (i%n)
    let b : Bindings := ⟨pairs,some choices⟩
    let mut same := 0
    for ctx in [:64] do
      let order := select b ctx
      let i := ctx%n
      unless order == [⟨UInt8.ofNat i,0⟩] ++ pairs.take i ++ pairs.drop (i+1) do
        throw <| IO.userError "priority"
      if order == pairs then same := same+1
    IO.println s!"{n},64,{same},{64-same}"
