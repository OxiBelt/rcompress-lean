import RCompress.Experiments.EntryMaximum

open RCompress Container Container.Access Container.Access.Extreme

namespace CEntryStudy

def check (d : Nat) : IO Unit := do
  let mut maximum := 0
  let mut minimum := 618
  let mut count := 0
  for width in [1:10] do
    for h in [tiny,full] do
      let e := entry width h
      if h.put.length ≥ 128^width || e.head.length ≥ 128^d then continue
      for j in [1:10] do
        let wire := Pad.field j e.ptr ++ Pad.field d e.head.length ++ e.head
        let some current := Entry.parser.all wire | throw <| IO.userError "entry"
        let some row := recover current | throw <| IO.userError "header"
        unless current == e && row.header == h && row.count == 0 && wire.length ≤ 617 &&
            row.start == 5+e.head.length && (Entry.parser.all wire.dropLast).isNone do
          throw <| IO.userError "width"
        count := count+1
        minimum := min minimum wire.length
        maximum := max maximum wire.length
  IO.println s!"{d},{count},{minimum},{maximum}"

end CEntryStudy

def main : IO Unit := do
  let item := wire 9 full
  unless item.length == 617 && (wire 1 tiny).length == 5 do throw <| IO.userError "extrema"
  let invalid := Pad.field 9 5 ++ Pad.field 9 600 ++ ((entry 9 full).head ++ [0])
  let some opaqueCopy := Entry.parser.all invalid | throw <| IO.userError "opaque"
  unless invalid.length == 618 && (recover opaqueCopy).isNone do throw <| IO.userError "extra"
  IO.println "copy_width,items,minimum,maximum"
  for d in [1:10] do CEntryStudy.check d
