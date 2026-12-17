import RCompress.Formats.Zlib.Preset.AgreementMeet

namespace Experiments.NBMeetStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

def run : IO Unit := do
  IO.println "size,middle,triples,forced,tight,strict,lowest"
  let ds := (List.finRange 11).flatMap fun i =>
    let p := examplePair i
    [p.1,p.2]
  let n := ds.length
  let matrix := (ds.map fun a => (ds.map (Signature.tag a)).toArray).toArray
  let weight := fun (i j : Nat) => ((matrix[i]?).getD #[])[j]?.getD 11
  for j in [:n] do
    let mut fixed := 0
    let mut tight := 0
    let mut strict := 0
    let mut low := 11
    for i in [:n] do
      unless weight i i == 10 && weight i j == weight j i do throw <| IO.userError "equality"
      for k in [:n] do
        let a := weight i j
        let b := weight j k
        let c := weight i k
        low := min low c
        unless min a b ≤ c && (a == b || c == min a b) do throw <| IO.userError "chain"
        if a != b then fixed := fixed+1
        if c == min a b then tight := tight+1 else strict := strict+1
    IO.println s!"{n},{j},{n*n},{fixed},{tight},{strict},{low}"

end Experiments.NBMeetStudy
