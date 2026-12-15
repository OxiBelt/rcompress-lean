import RCompress.Formats.Container.TileSeparation

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  IO.println "ordering_bit,bytes,words,pairs,successes,same_pointers_wrong_flag"
  for c in [Convention.main,.ordering] do
    let p : Profile := {convention := c}
    for n in [0:13] do
      let grid := words n
      let mut trials := 0
      let mut hits := 0
      let mut collisions := 0
      for a in grid do
        let before := initial c a
        let addresses := (Builder.dir (source a)).entries.map Entry.ptr
        for b in grid do
          let tail := Trailing.appendix (source b)
          let raw := before++tail
          let got := inspect p raw
          unless (Frame.parse raw).isSome && got.isSome == (a == b) &&
              (Stream.LayoutState.early p).packets Stream.full [before,tail] ==
                got.map (fun _ => ()) do throw <| IO.userError "cross"
          trials := trials+1
          if got.isSome then hits := hits+1
          else if addresses == (Builder.dir (source b)).entries.map Entry.ptr then
            collisions := collisions+1
      IO.println s!"{c == .ordering},{9+n},{grid.length},{trials},{hits},{collisions}"
