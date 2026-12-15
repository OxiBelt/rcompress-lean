import RCompress.Algorithms.Waves.StageWitness

open RCompress RCompress.LZ LZ.Wave
namespace WWitnessStudy

def run (r n : Nat) : IO Unit := do
  let maxStages := Profile.budget r n
  let target := scalar [11,19,47] 1 n
  let mut changes := 0
  let mut totalTasks := 0
  for s in [:maxStages+1] do
    let program := Uniform.build r n s
    let actual := perform (Profile.menu r) [11,19,47] (Profile.run n) program
    unless actual == some target && Profile.total.score program == (Uniform.lower r n s,s) do
      throw <| IO.userError "construct"
    let transitions := (program.zip program.tail).countP (fun t => t.1.mode != t.2.mode)
    changes := max changes transitions
    totalTasks := totalTasks+program.length
  IO.println s!"{r},{n},{maxStages+1},{totalTasks},{changes}"

end WWitnessStudy

def main : IO Unit := do
  IO.println "r,bytes,budgets,issued,most_mode_changes"
  for r in [:9] do
    for n in [0,1,2,3,4,7,8,9,13,16,17,31,32,33,63,64,65,127,128,129,255,256,257,258] do
      WWitnessStudy.run r n
