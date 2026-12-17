import RCompress.Formats.Container.LayoutRefusal
import RCompress.Formats.Container.Profiles.FourLayouts

namespace Experiments.NKCheckStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "fixture,bytes,partitions,capacities,profileChecks,accepted"
  let fixtures := Container.Stream.LayoutTests.files {}
  for (name,xs) in fixtures do
    let mut accepted := 0
    let mut checks := 0
    let caps := [0,1,3,4,7,16,128,xs.length]
    for cap in caps do
      for i in [0:xs.length+1] do
        let parts := [xs.take i,[],xs.drop i]
        let q := checkAll cap parts
        for profile in profiles do
          let ok := (Container.Stream.LayoutState.early profile).packets cap parts
          unless ok.isSome == q.allows profile do throw <| IO.userError "admission"
          checks := checks+1
          if ok.isSome then accepted := accepted+1
    IO.println s!"{name},{xs.length},{xs.length+1},{caps.length},{checks},{accepted}"

end Experiments.NKCheckStudy
