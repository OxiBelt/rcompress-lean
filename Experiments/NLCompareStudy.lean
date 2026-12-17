import RCompress.Algorithms.Reservation.FarthestFailure

namespace Experiments.NLCompareStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation

def run : IO Unit := do
  IO.println "profile,target,greedy,best,greedyWrites,bestWrites"
  for (name,p) in [("hardCap",plateau),("fractional",ratio 3 4 5 2 (by decide)),
      ("doubling",fixed 2 3 4),("single",fixed 1 2 4)] do
    for n in [0:13] do
      let g := Reservation.greedy p n
      let o := Reservation.oracle p n
      let render := fun a : Option (List Nat) =>
        (a.map (fun xs => String.intercalate "-" (xs.reverse.map toString))).getD "none"
      let fields := fun a : Option (List Nat) => (a.map (fun xs => toString xs.sum)).getD "none"
      if n ≤ 2 && g != o then throw <| IO.userError "too small"
      if name == "hardCap" && n == 3 then
        unless g.isNone && o == some [3,1] do throw <| IO.userError "dead end"
      IO.println s!"{name},{n},{render g},{render o},{fields g},{fields o}"

end Experiments.NLCompareStudy
