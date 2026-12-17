import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.ReuseIdentity

namespace Experiments.MHAliasStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "keys,bindings,mode,own,pooled,overlap,bytesSaved"
  for keys in [1,2,4,8,16,32,64] do
    let l : Masks.Library := ⟨s,Array.replicate (keys-1) s.dict.words,#[]⟩
    for n in [0,1,7,32,63,64] do
      let bs := (List.range n).map fun i => Binding.mk (UInt8.ofNat (i%keys)) 0
      let choices : List Policy := [fun _ _ => 2048,fun _ _ => 7,
        fun i _ => (i*17+3)%64, fun i _ => if i%5 == 0 then 128 else 0]
      for (policy,key) in choices.zipIdx do
        let xs := requests l policy bs
        let a := standalone l xs
        let b := footprint l xs
        let c := reuse l xs
        unless b+c == a && footprint l xs.reverse == b && reuse l xs.reverse == c do
          throw <| IO.userError "savings"
        IO.println s!"{keys},{n},{key},{a},{b},{c},{8*c}"

end Experiments.MHAliasStudy
