import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.PrunedDiagnostics

namespace Experiments.NKPruneStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "tailChunks,files,tests,accepted,rejected"
  let sink : Container.Stream.Sink Nat Nat :=
    { beginFrame := fun _ => some 0
      push := fun z a => if a.chunk.payloadSize == 17 then none else some (z+1)
      close := fun _ v => some v }
  let item := Store.piece [7]
  let rejected := Store.piece (List.replicate 14 8)
  let foot := Piece.footer ⟨0,0⟩
  for n in [0,1,2,4,16,64,256] do
    let rest := List.replicate n item
    let sequences := [[item,foot,foot]++rest,[item,foot,rejected]++rest,[rejected]++rest,
      [item]++rest,rest++[item,foot],rest++[item,foot,.padding 0]]
    let mut good := 0
    let mut bad := 0
    for row in sequences do
      let xs := Frame.put 4 row
      for cap in [0,3,4,16,17,128] do
        for parts in [[xs],xs.map (fun b => [b]),[xs.take 5,[],xs.drop 5]] do
          let full := (share sink).packets cap parts
          let fast := (guarded sink).packets cap parts
          unless full == fast do throw <| IO.userError "refusal"
          if full.isSome then good := good+1 else bad := bad+1
    IO.println s!"{n},{sequences.length},{good+bad},{good},{bad}"

end Experiments.NKPruneStudy
