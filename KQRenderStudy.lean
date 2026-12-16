import RCompress.Formats.Zstd.Templates.Schedule.RenderPath

open RCompress Zstd Huffman Templates Templates.Schedule

def main : IO Unit := do
  IO.println "chunks,period,marked,body,baseline,recovered"
  for n in [0,1,2,3,6,11,17,39] do
    for p in [1,2,5,13] do
      let xs := (List.range n).map fun i =>
        (List.range (17+3*i)).map fun j => UInt8.ofNat (100*((i/p)%2)+(i+j)%16)
      let js := jobs xs
      let f := (Schedule.loop js).view
      let ms := (f.best none).marks
      let bs := render none ms n xs
      let got := (Templates.loop (Group.ctx .rfc) noTracks [] xs.flatten.length bs).map Prod.fst
      let total := (Group.body bs).length
      unless got == some xs.flatten && total == price f none js && total ≤ baseline js do
        throw <| IO.userError "render"
      IO.println s!"{n},{p},{ms.length},{total},{baseline js},{xs.flatten.length}"
