import RCompress.Algorithms.Seeds.InitialPrices

namespace Experiments.NEBudgetStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,source,fillWrites,padWrites,indexWrites"
  for w in [0,1,8,255,256,32768,1048576,8388608] do
    for n in ([0,1,w/4,w/2-1,w/2,w/2+1,w-1,w,w+1,3*w+1] : List Nat).eraseDups do
      let f := fillWrites w n
      let p := padWrites w n
      let s := slotWrites w n
      unless s ≤ min p f && (decide (p < f) == decide (0 < w ∧ w < 2*n)) do
        throw <| IO.userError "write crossover"
      IO.println s!"{w},{n},{f},{p},{s}"

end Experiments.NEBudgetStudy
