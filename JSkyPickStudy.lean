import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.SkylinePicker

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,width,positions,offers,kept,replaced"
  let v := List.replicate 9 (0 : UInt8) ++ [1,1,1,1] ++ List.replicate 11 0
  for (b,id) in [Learned.dense,Extreme.model,Skyline.FarChoice.studyBook,trained []].zipIdx do
    for w in [1,2,8,16,32] do
      let r : Learned.Request := ⟨v,v,7,10,w,128⟩
      let mut all := 0
      let mut kept := 0
      let mut replaced := 0
      let test := Test.flat (b.rate r) b.fixed
      for i in [v.length:2*v.length] do
        let xs := r.work.restricted.edges i
        let live := xs.filter b.enabled
        let ys := Skyline.Schedule.edges b r .tree i
        unless ys == Skyline.Schedule.edges b r .scalar i &&
            ys.all live.contains && ys.length ≤ live.length do throw <| IO.userError "emission"
        all := all+live.length
        kept := kept+ys.length
        for t in live do
          unless ys.any (fun u => test.usable w 128 u t) do throw <| IO.userError "replacement"
          if !ys.contains t then replaced := replaced+1
      IO.println s!"{id},{w},{v.length},{all},{kept},{replaced}"
