import RCompress.Formats.Deflate.Learned.LearnedRunAllWidths

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "fresh,width,frontier,minimum,maximum,bytes"
  for f in [false,true] do
    for w in [1,2,3,4,5,6,7,8,9,10,12,15,16,31,32,33,64,69,70,71,72,96,128] do
      let b := Learned.Run.book f
      let r := Learned.Run.atWidth f w
      let xs := Reach.schedule b .widths .binary r
      let precise := xs.map Solution.price
      let reference := if w = 1 then [(225,r.source.length)] else
        (List.range 8).map (Learned.Run.score f w)
      let bytes := (project xs).map bytePrice
      unless precise.length == reference.length && reference.all precise.contains &&
          bytes == [(29,Learned.Run.floor f w 0)] do throw <| IO.userError "classification"
      let issues := precise.map Prod.snd
      IO.println s!"{f},{w},{precise.length},{issues.min?.getD 0},{issues.max?.getD 0},{bytes.length}"
