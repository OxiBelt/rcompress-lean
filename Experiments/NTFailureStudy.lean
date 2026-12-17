import RCompress.Algorithms.Reservation.DemandRegret
import RCompress.Algorithms.Reservation.GreedyBoundaries

namespace Experiments.NTFailureStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "initial,second,third,cap,targets,bothReach,agree,onlyTie,loseBoth,miss,missedRegret"
  for a in [1:5] do
    for b in [a:7] do
      for c in [b:9] do
        let p : Budget := {
          cap := fun n => ⟨if n ≤ 1 then a else if n ≤ 2 then max a b else if n ≤ 3 then max (max a b) c else max (max (max a b) c) 10,20,60⟩
          monotone := by
            intro i j le
            simp only [Bill.within]
            split <;> split <;> repeat' first | omega | split
        }
        let mut equal := 0
        let mut tie := 0
        let mut both := 0
        let mut no := 0
        let mut matched := 0
        let mut lossOnly := 0
        for v in [1:11] do
          match out : Plan.build p v with
          | .error _ =>
            unless (greedy p v).isNone do throw <| IO.userError "illegal"
          | .ok _ =>
            let some ys := Regret.solve p v | throw <| IO.userError "available"
            let some xs := greedy p v | do
              no := no+1
              continue
            matched := matched+1
            let g := (Regret.evaluate (profile out) xs).2
            let best := (Regret.evaluate (profile out) ys).2
            if ys == xs then equal := equal+1
            else if g == best then tie := tie+1
            else if ys.sum < xs.sum then both := both+1
            else lossOnly := lossOnly+1
        IO.println s!"{a},{b},{c},10,10,{matched},{equal},{tie},{both},{no},{lossOnly}"

end Experiments.NTFailureStudy
