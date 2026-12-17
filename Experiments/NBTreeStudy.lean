import RCompress.Formats.Zlib.Preset.AgreementMerge

namespace Experiments.NBTreeStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "members,first,triples,associative,ordered,swappedWitness"
  let tails := [0,15,16,17,255,256,257]
  let samples : List Bytes := [[],[0],[0,1]] ++ tails.flatMap fun i =>
    let t := List.replicate i (17:UInt8)
    [Preset.a t,Preset.z t]
  let groups := samples.map Group.single
  for (x,j) in groups.zipIdx do
    let mut seen := 0
    let mut count := 0
    for y in groups do
      for z in groups do
        let a := (x.merge y).merge z
        let b := x.merge (y.merge z)
        let c := (x.merge z).merge y
        let d := (y.merge x).merge z
        unless a == b && a == c && a.code == d.code do throw <| IO.userError "merge"
        if a != d then count := count+1
        seen := seen+1
    IO.println s!"{groups.length},{j},{seen},{seen},{seen},{count}"

end Experiments.NBTreeStudy
