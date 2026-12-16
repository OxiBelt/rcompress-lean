import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.SkylineBuckets

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  let data := [[],[0,32769],List.range' 1 128,(List.range' 1 128).reverse,
    offsets.flatMap (fun t => [t.base,t.last,t.base]),Extreme.distances,
    (List.range 128).map (fun i => (i*383+47)%32769)]
  IO.println "book,set,width,offers,live,slots,occupied,baseline"
  for (b,id) in [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model].zipIdx do
    for (ds,k) in data.zipIdx do
      for w in [1,2,4,8,16,32,128,8194,16385] do
        let a := Bank.build b.books w ds
        let eligible := ds.filter (fun x => decide (Live b.books x))
        let xs := a.toList.filterMap (fun x => x)
        let valid := eligible.all fun x => xs.any (fun y =>
          Skyline.key b.books w x == Skyline.key b.books w y && decide (Beats b.books w y x))
        unless valid && xs.all eligible.contains && a.size == slots w && xs.length ≤ a.size do
          throw <| IO.userError "slot"
        let cost := (Skyline.order b.books w).cost eligible
        IO.println s!"{id},{k},{w},{ds.length},{eligible.length},{a.size},{xs.length},{cost}"
