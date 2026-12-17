import RCompress.Formats.Shared.Search.Share.BuiltinWork

namespace Experiments.LYResultStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let js := jobs d.transforms
  let fs := families js
  let all := fun (_ : Job) => Share.Path.project
  IO.println "base,words,fields,classes,families,priorKeys,sharedKeys,priorBytes,sharedBytes,savedBytes"
  for n in [4:25] do
    let b := band d n
    let mut priorKeys := 0
    let mut sharedKeys := 0
    let mut priorBytes := 0
    let mut sharedBytes := 0
    let mut count := 0
    let mut tables := 0
    for f in fs do
      let c := clients n all js f
      let dir := shared b n f all (members js f)
      let bytes := footprint dir
      unless bytes == dir.size*f.extent n && dir.size ≤ b.size do throw <| IO.userError "dimension"
      if c > 0 then tables := tables+1
      count := count+c
      priorKeys := priorKeys+c*dir.size
      priorBytes := priorBytes+c*bytes
      sharedKeys := sharedKeys+dir.size
      sharedBytes := sharedBytes+bytes
    unless sharedBytes == storedBytes b n all js && sharedBytes ≤ b.size*n*fs.length &&
        sharedKeys ≤ b.size*fs.length && sharedBytes ≤ priorBytes do throw <| IO.userError "retained"
    IO.println s!"{n},{b.size},{d.transforms.size},{count},{tables},{priorKeys},{sharedKeys},{priorBytes},{sharedBytes},{priorBytes-sharedBytes}"

end Experiments.LYResultStudy
