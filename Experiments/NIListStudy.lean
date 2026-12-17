import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.RegistryReport
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice
import RCompress.Formats.Zstd.Catalogue.Relabel.RedirectSeries

namespace Experiments.NIListStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "frames,skips,oldLength,newLength,oldFields,newFields,exactSaving"
  let cfg := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let ids := [1,256,65536,65537]
  let select := fun i => if i == 65537 then 0 else if i == 65536 then 2 else i
  let rows : List Entry := ids.map (fun i => ⟨i,.raw i (List.replicate 8 (i%251).toUInt8)⟩)
  let .ok a := provision cfg rows | throw <| IO.userError "send"
  let .ok b := provision cfg (rows.map (fun e => Relabel.assign (select e.slot) e.src))
    | throw <| IO.userError "receive"
  let skip := Wire.little 4 0x184d2a50 ++ Wire.little 4 2 ++ [1,2]
  for n in [0,1,2,3,4,7,16,31,64,128,256] do
    let pieces := (List.range n).map fun j =>
      let id := ids[j%ids.length]?.getD 0
      let data := [j.toUInt8,(2*j+1).toUInt8]
      if j%5 == 4 then skip else Dict.frame id [selectBlock true data] (j%2 == 0) data
    let xs := pieces.flatten
    let some fs := readSeries n xs | throw <| IO.userError "series"
    let some next := Relabel.walk a.settings b.settings select xs.length n xs
      | throw <| IO.userError "walk"
    let before := fieldCost id fs
    let after := fieldCost select fs
    unless xs.length+after == next.length+before &&
        (a.file (2*n) pieces).toOption == (b.file (2*n) [next]).toOption do
      throw <| IO.userError "aggregate size"
    if n > 0 && (Relabel.walk a.settings b.settings select xs.length (n-1) xs).isSome then
      throw <| IO.userError "fuel"
    IO.println s!"{n},{n/5},{xs.length},{next.length},{before},{after},{before-after}"

end Experiments.NIListStudy
