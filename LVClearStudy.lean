import RCompress.Formats.Brotli.Reference.MaximumHit
import RCompress.Formats.Brotli.Reference.ContextCharge

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

open Boundary.Context

def main : IO Unit := do
  IO.println "field,map,raw,short,difference"
  for active in [false,true] do
    let m := if active then some (List.replicate 64 (0 : UInt8)) else none
    let f : Shared.File := ⟨[],[],[Peak.identityTable],[⟨0,0⟩],m⟩
    let g := trim f 0
    for k in [:9] do
      let field := List.replicate k (128 : UInt8) ++ [0]
      let a := f.writeWith field
      let b := g.writeWith field
      unless Shared.File.read false a == some f && Shared.File.read false b == some g &&
        a.length == b.length + (if active then 64 else 0) do throw <| IO.userError "charge"
      IO.println s!"{field.length},{active},{a.length},{b.length},{a.length-b.length}"
