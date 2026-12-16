import RCompress.Formats.Deflate.Learned.LearnedRunSharp

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "fresh,choices,shortest_bits,shortest_issues,fastest_bits,fastest_issues,bytes,penalty"
  for f in [false,true] do
    let r := Learned.Run.query f
    let b := Learned.Run.book f
    let xs := Reach.schedule b .widths .powers r
    let ys := project xs
    let some smallChoice := xs.find? (fun x => x.price.1 == 225)
      | throw <| IO.userError "bits"
    let [fastest] := ys | throw <| IO.userError "bytes"
    let bits := smallChoice.price.1
    let issues := smallChoice.price.2
    let bytes := (b.raw fastest.tokens).length
    unless issues == r.source.length && fastest.price == (232,1) &&
        (b.raw smallChoice.tokens).length == bytes && bytes == 29 do throw <| IO.userError "bound"
    IO.println s!"{f},{xs.length},{bits},{issues},{fastest.price.1},{fastest.price.2},{bytes},{issues-1}"
