import RCompress.Formats.Deflate.Learned.LearnedRoundedLoss

open RCompress LZ Wave Wave.Joint Deflate Deflate.Learned
def main : IO Unit := do
  let ref := trained [.lit 0,.lit 0,.copy 1 3,.lit 1,.lit 2]
  let b := Seeded.studyBook
  unless b.fields == ref.fields && b.books.literals == ref.books.literals &&
      b.books.distances == ref.books.distances do throw <| IO.userError "training"
  IO.println "cap,width,points,rounded,issue_excess"
  for cap in [0,1,2,3,4,8] do
    for w in [1,2,3,4,8] do
      let r := JointFixed.Request.full [0] [0,0,0] 7 w cap
      let xs := Reach.schedule b .widths .binary r
      let ys := project xs
      let plans := oracle b r
      unless (xs.map Solution.price).all plans.contains && plans.length == xs.length &&
          xs.all (fun x => readStream .complete 32768 [0] 3 (b.raw x.tokens) ==
            some (r.source,[])) do throw <| IO.userError "policy"
      let issues := plans.map Prod.snd
      let gap := issues.foldl max 0 - (issues.min?.getD 0)
      IO.println s!"{cap},{w},{plans.length},{ys.length},{gap}"
