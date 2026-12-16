import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedDistanceOrder

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "book,width,offers,live,kept,fees,comparisons,far"
  let ds := offsets.flatMap fun band => [band.base,(band.base+band.last)/2,band.last]
  for (b,k) in [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model].zipIdx do
    for w in [1,2,3,4,5,8,16,32,64,256,1024,4096,8192,8193,8194,16385] do
      let active := ds.filter fun d => decide (Skyline.Live b.books d)
      let order := Skyline.order b.books w
      let xs := Skyline.keep b.books w ds
      let fees := xs.map (Skyline.fee b.books)
      let far := xs.countP (· ≥ w)
      unless active.all (fun d => xs.any (fun e => order.test e d)) && far ≤ 1 &&
          xs.length ≤ 27 && fees.eraseDups.length == xs.length do
        throw <| IO.userError "skyline"
      IO.println s!"{k},{w},{ds.length},{active.length},{xs.length},{fees.length},{order.cost active},{far}"
