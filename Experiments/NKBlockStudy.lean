import RCompress.Formats.Container.Store
import RCompress.Formats.Container.Profiles.PermanentRefusal

namespace Experiments.NKBlockStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "generator,fixture,prefixes,blocked,extensions,revived"
  let suffixes := [[],[Piece.padding 0],[Store.piece [8]],[Piece.footer ⟨0,0⟩],
    [Store.piece [],Piece.footer ⟨0,0⟩]]
  for c in [Convention.main,.ordering] do
    let mode := if c == .main then "main" else "ordering"
    for (name,xs) in Container.Stream.LayoutTests.files ⟨c,false⟩ do
      if let some f := Frame.parse xs then
        let mut dead := 0
        let mut extended := 0
        for i in [0:f.entries.length+1] do
          let state := (f.entries.take i).foldl Monitor.update (Profiles.begin f.flags)
          if blocked state then
            dead := dead+1
            for more in suffixes do
              let q := (Builder.rows more).foldl Monitor.update state
              unless blocked q && verdict (tally 42 q) == .neither do
                throw <| IO.userError "revival"
              extended := extended+1
        IO.println s!"{mode},{name},{f.entries.length+1},{dead},{extended},0"

end Experiments.NKBlockStudy
