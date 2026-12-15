import RCompress.Formats.Container.PaddingCoalesce

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "extent,histories,original_chunks,normalized_chunks,largest_drop,multi_group_gaps,checked_closings"
  for n in List.range 15 ++ [16,24,48,64,103,128,129,130,256,512,16386] do
    let cases := if n ≤ 14 then words n else
      let size := (roll base n).here
      let test := if n > 1024 then [0] else (List.range 33).map fun i => i*(size-1)/32
      test.filterMap fun j => Snapshot.load n j
    let mut left := 0
    let mut right := 0
    let mut drop := 0
    let mut special := 0
    let mut checks := 0
    for ts in cases do
      let ps := Group.pack ts
      unless Group.expand ps == ts && Group.pack (Group.expand ps) == ps &&
          ps.length ≤ ts.length do throw <| IO.userError "normal"
      left := left+ts.length
      right := right+ps.length
      drop := max drop (ts.length-ps.length)
      for p in ps do
        if let .pad k := p then
          if Pad.widthFor k != SelfSize.width (Pad.payload k) then special := special+1
      for c in [Convention.main,.ordering] do
        let x := Group.start c ts
        let y := initial c ts
        let some f := Frame.parse x | throw <| IO.userError "frame"
        unless x.length == y.length && f.chunks.length == ps.length+1 &&
            expected f.entries == Builder.dir (source ts) do throw <| IO.userError "addresses"
        let good := Trailing.appendix (source ts)
        let p : Policy := {profile := {convention := c}}
        for tail in [good,good.dropLast,good++[255]] do
          let got := extract p std 0 (x++tail)
          let want := extract p std 0 (y++tail)
          unless got == want && got.isSome == (tail == good) do throw <| IO.userError "suffix"
          checks := checks+1
    IO.println s!"{n},{cases.length},{left},{right},{drop},{special},{checks}"
