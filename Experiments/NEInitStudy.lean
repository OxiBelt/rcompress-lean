import RCompress.Algorithms.Seeds.PaddedInitial

namespace Experiments.NEInitStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,starts,replayAttempts,success,invalid,limit"
  for w in [0,1,2,4,16,257,32768] do
    let mut ok := 0
    let mut bad := 0
    let mut limit := 0
    let sizes := [0,1,4,w-1,w,w+1,2*w+3]
    for size in sizes do
      let a := ((List.range size).map (fun i => (17*i+i/199).toUInt8)).toArray
      let seed := direct w a
      let original := Tape.init w a.toList
      unless seed == original && directList w a.toList == seed do
        throw <| IO.userError "initial fields"
      for e in [Tape.serialEngine,Tape.splitEngine,Tape.vectorEngine 7] do
        for k in [0,3,7,20] do
          for d in [0,1,w,w+1,size,size+1] do
            let run := fun s => Tape.run e ⟨w,3,258⟩ s k [.lit 88,.copy d 6]
            match run seed,run original with
            | .ok a,.ok b =>
              unless a == b do throw <| IO.userError "physical result"
              ok := ok+1
            | .error .invalid,.error .invalid => bad := bad+1
            | .error .outputLimit,.error .outputLimit => limit := limit+1
            | _,_ => throw <| IO.userError "first error"
    IO.println s!"{w},{sizes.length},{ok+bad+limit},{ok},{bad},{limit}"

end Experiments.NEInitStudy
