import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Profiles.ArchiveDiagnostic

namespace Experiments.NKReadStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "generator,name,wire,groups,queries,accepted,extractions"
  let some std := Brotli.standard | throw <| IO.userError "data"
  let policy : Policy := {}
  for convention in [Convention.main,.ordering] do
    let profile := Profile.mk convention false
    let kind := if convention == .main then "main" else "ordering"
    for (name,xs) in Container.Stream.LayoutTests.files profile do
      let mut attempts := 0
      let mut ok := 0
      let mut got := 0
      for cap in [0,3,8,16,128,xs.length] do
        for k in [0,1,2,3,4,8,4096] do
          for parts in [[xs],xs.map (fun b => [b]),[xs.take 5,[],xs.drop 5]] do
            let all := readAll policy std k cap parts
            attempts := attempts+1
            if all.isSome then got := got+1
            let mut any := false
            for q in profiles do
              let baseline := Container.Stream.Extraction.decode (under policy q) std k cap parts
              unless baseline == Profiles.select q all do throw <| IO.userError "projection"
              if baseline.isSome then
                ok := ok+1
                any := true
            unless any == all.isSome do throw <| IO.userError "no accepting convention"
      IO.println s!"{kind},{name},{xs.length},{attempts},{4*attempts},{ok},{got}"

end Experiments.NKReadStudy
