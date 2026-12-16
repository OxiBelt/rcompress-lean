import RCompress.Formats.Deflate.Learned.LearnedRunAllGaps

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "fresh,w,shortest,fastest,excess,ceiling"
  for f in [false,true] do
    let b := Learned.Run.book f
    for w in [1,2,3,4,5,6,7,8,9,10,16,24,32,64,70,71,128] do
      let r := Learned.Run.atWidth f w
      let fields := Reach.schedule b .paired .powers r
      let some slow := fields.find? (fun x => x.price.1 == 225)
        | throw <| IO.userError "minimum"
      let [(29,fast)] := (project fields).map bytePrice
        | throw <| IO.userError "bytes"
      let bound := r.source.length - (r.source.length+w-1)/w
      unless slow.price.2-fast == bound do throw <| IO.userError "maximum"
      IO.println s!"{f},{w},{slow.price.2},{fast},{slow.price.2-fast},{bound}"
