import RCompress.Formats.Container.TileExtent

open RCompress RCompress.Container Tiles

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,padding_after,left_extent,histories,comparisons,accepted,cross_size,same_directory_wrong_offset"
  let family := (List.range 11).flatMap words
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Policy := {profile := {convention := c,paddingAfterFooter := pad}}
      for n in List.range 11 do
        let group := words n
        let mut accepted := 0
        let mut cross := 0
        let mut pointers := 0
        for ts in group do
          let before := initial c ts
          let original := Builder.dir (source ts)
          for us in family do
            let tail := Trailing.appendix (source us)
            let parsed := Frame.parse (before++tail)
            let got := Gaps.Accept p std before tail
            unless parsed.isSome && got == (ts == us) do throw <| IO.userError "alignment"
            if got then accepted := accepted+1
            if n != span us then
              cross := cross+1
              if original == Builder.dir (source us) then pointers := pointers+1
        IO.println s!"{c == .ordering},{pad},{n},{group.length},{group.length*family.length},{accepted},{cross},{pointers}"
