import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedAntichain

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  let books := [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model]
  IO.println "book,width,limit,candidates,kept,keys,collisions"
  for (b,id) in books.zipIdx do
    let all := offsets.flatMap (fun r => [r.base,r.last])
    for w in [1,2,3,4,5,6,8,9,16,17,32,64,128,256,1024,4096,6145,8193,8194,16384,16385] do
      let ds := all.filter fun d => decide (Skyline.Live b.books d)
      let key := Skyline.key b.books w
      let seen := ds.map key
      let zs := Skyline.keep b.books w ds
      let maxSize := Skyline.slots w
      let valid := ds.all fun d => ds.all fun e =>
        key d != key e || decide (Skyline.Beats b.books w d e ∨ Skyline.Beats b.books w e d)
      unless valid && zs.length ≤ maxSize && (zs.map key).eraseDups.length == zs.length &&
          seen.all (· < maxSize) do throw <| IO.userError "collisions"
      IO.println s!"{id},{w},{maxSize},{ds.length},{zs.length},{seen.eraseDups.length},{ds.length-seen.eraseDups.length}"
