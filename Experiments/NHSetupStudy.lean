import RCompress.Formats.Zstd.Catalogue.CatalogueValidity

namespace Experiments.NHSetupStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "scope,entries,manifests,accepted,duplicate,malformed,mismatch,refused"
  let items : List Entry := [⟨0,.raw 0 (List.replicate 8 0)⟩,
    ⟨0,.raw 13 (List.replicate 9 1)⟩,⟨13,.raw 13 (List.replicate 9 1)⟩,
    ⟨13,.raw 13 (List.replicate 9 2)⟩,⟨32768,.raw 32768 (List.replicate 8 3)⟩,
    ⟨42,.raw 42 []⟩,⟨43013,.raw 42 (List.replicate 8 5)⟩,
    ⟨2^31,.raw (2^31) (List.replicate 8 7)⟩,⟨1,.formatted [1,2,3]⟩]
  for direction in [Scope.localUse,.assigned,.strict] do
    let contract := Contract.mk 131072 .inclusive direction (fun i =>
      if i == 13 then some (.raw 13 (List.replicate 9 1)) else none)
    let mut yes := 0
    let mut dup := 0
    let mut bad := 0
    let mut wrong := 0
    let mut denied := 0
    for a in items do
      for b in items do
        for c in items do
          let es := [a,b,c]
          let expected := (es.map Entry.slot).eraseDups.length == 3 &&
            es.all (fun e => (openEntry contract e).isOk)
          let installed := Catalogue.compile contract es
          unless installed.isOk == expected do throw <| IO.userError "manifest"
          match installed with
          | .ok _ => yes := yes+1
          | .error (.malformed _) => bad := bad+1
          | .error (.duplicate _) => dup := dup+1
          | .error (.mismatch ..) => wrong := wrong+1
          | .error (.refused _) => denied := denied+1
    let label := match direction with
      | .localUse => "local"
      | .assigned => "assigned"
      | .strict => "strict"
    IO.println s!"{label},{items.length},{items.length^3},{yes},{dup},{bad},{wrong},{denied}"

end Experiments.NHSetupStudy
