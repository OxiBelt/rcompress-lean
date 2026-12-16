import RCompress.Formats.Deflate.Learned.DistanceHistory
import RCompress.Formats.Deflate.Learned.LearnedPriceDip
import RCompress.Formats.Deflate.Learned.SkylineFrontier

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline
def main : IO Unit := do
  IO.println "book,width,samples,raw,live,retained,changed_paths"
  for (b,id) in [Learned.dense,Skyline.FarChoice.studyBook,Extreme.model].zipIdx do
    for w in [1,2,4,8,16,32,64,1024,8194,16385] do
      let mut total := 0
      let mut retained := 0
      let mut active := 0
      let mut changed := 0
      let coord (d : Nat) := (Skyline.fee b.books d,min w d)
      for n in [:23] do
        let input := offsets.flatMap fun x => [x.base,x.last]
        let xs := input.drop n ++ input.take n
        let ds := if n%2 == 0 then xs else xs.reverse
        let before := Skyline.keep b.books w ds
        let after := Skyline.select b.books w ds
        let chosen := after.map coord
        let live := ds.filter (fun d => decide (Live b.books d))
        unless (before.map coord).all chosen.contains && before.length == after.length &&
            live.all (fun d => after.any (fun e => decide (Beats b.books w e d))) do
          throw <| IO.userError "frontier"
        total := total+ds.length
        active := active+live.length
        retained := retained+after.length
        if before != after then changed := changed+1
      IO.println s!"{id},{w},23,{total},{active},{retained},{changed}"
