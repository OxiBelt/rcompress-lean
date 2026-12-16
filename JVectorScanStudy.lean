import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.SkylineNetwork

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,width,inputs,slots,unused,compacted,kept"
  let pool := offsets.flatMap (fun q => [q.base,q.last])
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook].zipIdx do
    for w in [1,2,3,4,5,8,16,32,64,128,256,1024,8193,8194,16385] do
      let mut total := 0
      let mut kept := 0
      for i in [:32] do
        let ds := pool.zipIdx.filterMap fun (d,j) => if j%32 < i then some d else none
        let q := Bank.build b.books w ds
        let expected := frontier b.books w (Bank.compact q)
        let parallel := Network.tree b.books w 5 q.toList
        let got := parallel.emit 0 29
        unless expected == got && parallel.limits == summary b.books w (Bank.compact q) do
          throw <| IO.userError "network"
        total := total+(Bank.compact q).length
        kept := kept+got.length
      let n := Skyline.slots w
      IO.println s!"{id},{w},32,{n},{32*n-total},{total},{kept}"
