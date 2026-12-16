import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineSorted

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,width,live,occupied,dominated,keys_ascending"
  let ds := (offsets.flatMap (fun x => [x.last,x.base])).reverse
  for (b,id) in [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model].zipIdx do
    for w in [1,2,4,8,16,32,64,512,8194,16385] do
      let ys := Bank.partialSet b.books w ds
      let ks := ys.map (Skyline.key b.books w)
      let all := ds.filter (fun x => decide (Live b.books x))
      let monotone := (ks.zip ks.tail).all (fun (x,y) => x < y)
      let xs := Skyline.keep b.books w ys
      unless monotone && all.all (fun d => xs.any fun e => decide (Beats b.books w e d)) do
        throw <| IO.userError "ordered"
      IO.println s!"{id},{w},{all.length},{ys.length},{ys.length-xs.length},{monotone}"
