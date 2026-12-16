import RCompress.Formats.Zstd.Templates.Schedule.ScheduleOracle

open RCompress Zstd.Templates.Schedule

def words (jobs : List Job) : Nat → List (List Job)
  | 0 => [[]]
  | n+1 => (words jobs n).flatMap (fun xs => jobs.map (·::xs))

def main : IO Unit := do
  let jobs : List Job := [⟨8,10,[0]⟩,⟨18,9,[0,50]⟩,⟨19,14,[50,240]⟩,⟨32,11,[240]⟩]
  IO.println "blocks,scenarios,states,paths,tied,improved"
  for n in [:6] do
    let inputs := words jobs n
    let mut paths := 0
    let mut tied := 0
    let mut improved := 0
    for js in inputs do
      let f := (loop js).view
      for s in [none,some 0,some 50,some 240] do
        let vs := costs s js
        let actual := price f s js
        unless vs.min? == some actual do throw <| IO.userError "oracle"
        paths := paths+vs.length
        if vs.count actual > 1 then tied := tied+1
        if actual < baseline js then improved := improved+1
    IO.println s!"{n},{inputs.length},4,{paths},{tied},{improved}"
