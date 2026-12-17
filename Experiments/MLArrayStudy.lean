import RCompress.Formats.Brotli.Snapshots.Pages.ThinHeader

namespace Experiments.MLArrayStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "pages,patterns,checks,flatBytes,totalPacked,zeroCases,maxStride"
  for n in [:8] do
    let mut maxWidth := 0
    let mut checked := 0
    let mut used := 0
    let mut zeros := 0
    for c in [:5^n] do
      let widths := (List.range n).map (fun i => c/5^i%5)
      let marks := Narrow.compress (Ends.marks widths)
      let mut total := 0
      for (w,i) in widths.zipIdx do
        let a := Ends.point marks i
        let b := Ends.point marks (i+1)
        unless a == total && b == a+w do throw <| IO.userError "endpoints"
        total := b
        checked := checked+1
      unless marks.stride == Narrow.space total && marks.bytes.size == (n*marks.stride+7)/8 do
        throw <| IO.userError "packing"
      used := used+marks.bytes.size
      if marks.stride == 0 then zeros := zeros+1
      maxWidth := max maxWidth marks.stride
    IO.println s!"{n},{5^n},{checked},{3*n*5^n},{used},{zeros},{maxWidth}"

end Experiments.MLArrayStudy
