import RCompress.Formats.Container.Profiles.ProfileState

namespace Experiments.NKStateStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "generator,padding,files,successfulParses,prefixes,projections"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let name := if c == .main then "main" else "ordering"
      let fixtures := Container.Stream.LayoutTests.files ⟨c,pad⟩
      let mut parsed := 0
      let mut checks := 0
      for (_,xs) in fixtures do
        if let some f := Frame.parse xs then
          parsed := parsed+1
          for i in [0:f.entries.length+1] do
            let head := f.entries.take i
            let s := head.foldl Monitor.update (Profiles.begin f.flags)
            for other in [Convention.main,.ordering] do
              for last in [false,true] do
                let p := Profile.mk other last
                let original := Container.Stream.LayoutState.result p f.flags head
                unless s.read p == original do throw <| IO.userError "projection"
                checks := checks+1
      IO.println s!"{name},{pad},{fixtures.length},{parsed},{checks/4},{checks}"

end Experiments.NKStateStudy
