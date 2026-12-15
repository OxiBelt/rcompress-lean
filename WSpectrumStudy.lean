import RCompress.Algorithms.Waves.StageSpectrum

open RCompress RCompress.LZ LZ.Wave
namespace WSpectrumStudy

def test (r n : Nat) (runDP : Bool) : IO Unit := do
  let stop := Profile.budget r n
  let mut points := 0
  if runDP then
    let xs := Profile.run n
    let best := Profile.profile Profile.total r xs
    let fast := Uniform.spectrum r n
    unless fast.all best.contains && best.all fast.contains && best.length == stop+1 do
      throw <| IO.userError "spectrum"
    for s in [:stop+4] do
      let a := Uniform.request r n s
      let count := Uniform.costGroups a
      let optimum := ((best.filter (fun p => p.2 ≤ s)).map Prod.fst).min?
      unless count.2 ≤ s && optimum == some count.1 &&
          perform (Profile.menu r) [7] xs (Uniform.openGroups a) == some (List.replicate n 7) do
        throw <| IO.userError "budget"
      points := points+1
  let few := Uniform.costGroups (Uniform.request r n stop)
  let half := Uniform.costGroups (Uniform.request r n (stop/2))
  unless few.1 == rounds (2^r) n && half.1 ≥ few.1 do throw <| IO.userError "ordering"
  IO.println s!"{r},{n},{stop+1},{few.1},{half.1},{points}"

end WSpectrumStudy

def main : IO Unit := do
  IO.println "r,length,cardinality,min_issues,midpoint_issues,executed_queries"
  for r in [:7] do
    for n in [0,1,2,3,4,5,7,8,9,12,17,25,31,32,33,45,64] do WSpectrumStudy.test r n true
    for n in [258,65535,131072,2^20] do WSpectrumStudy.test r n false
