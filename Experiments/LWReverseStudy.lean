import RCompress.Formats.Shared.Search.OriginRequest

namespace Experiments.LWReverseStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  IO.println "case,mode,modulus,parameters,exact,badSignedInverse"
  let words : List Bytes := [[],[97,98],[192,255],[225,19,192],[240,0,0,0],[97,247,127,255,0]]
  for (word,j) in words.zipIdx do
    for mode in [false,true] do
      let f := Family.moving mode
      let key := f.source word
      let mut bad := 0
      for n in [:65536] do
        let p : Parameter := ⟨n%65536,Nat.mod_lt _ (by decide)⟩
        let core := wire mode p word
        let q := request (f.target core) p
        unless q == key && (q == f.source word.reverse) == (wire mode p word.reverse == core) do
          throw <| IO.userError "phase"
        if wire mode (negate p) core != word then bad := bad+1
      IO.println s!"{j},{mode},{period mode word},65536,65536,{bad}"

end Experiments.LWReverseStudy
