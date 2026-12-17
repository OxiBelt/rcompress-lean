import RCompress.Formats.Shared.Search.Share.SharedRefinement

namespace Experiments.LYProofStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let f : Shared.File := {lz := []}
  let modes := [Share.static .scan,Share.static .post,Share.static .project,smaller]
  let indexes := modes.map fun choice => Share.index choice s f
  let some baseline := indexes.head? | throw <| IO.userError "baseline"
  IO.println "base,targets,profiles,recognized,bytes,misses"
  for n in Length.bases do
    let w := (band d n).size
    let tests := [0,1,w-1,w*3,w*9+2,d.capacity n-1].filterMap (d.get n)
    let mut accepted := 0
    let mut total := 0
    for out in tests++[[],List.replicate 38 65] do
      let expected := baseline.write out
      for ix in indexes do
        unless ix.write out == expected do throw <| IO.userError "wire"
      if let some result := expected then
        unless Brotli.decompress s out.length result == some out do throw <| IO.userError "read"
        accepted := accepted+1
        total := total+result.length
    IO.println s!"{n},{tests.length+2},{modes.length},{accepted},{total},{tests.length+2-accepted}"

end Experiments.LYProofStudy
