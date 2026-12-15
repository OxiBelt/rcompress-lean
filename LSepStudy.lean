import RCompress.Formats.Container.DirectorySeparation

open RCompress RCompress.Container RCompress.Container.Gaps

namespace LSepStudy

def all (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n+1 => (all k n).flatMap fun xs => (List.finRange k).map (· :: xs)

def trial (p : Profile) (k n : Nat) : IO Unit := do
  let variants := all k n
  let mut count := 0
  let mut positive := 0
  let mut noCost := 0
  for xs in variants do
    let start := data p.convention xs
    for ys in variants do
      let terms := appendix ys
      let expected := xs == ys
      let joined := start ++ terms
      let full := inspect p joined
      unless (Frame.parse joined).isSome && full.isSome == expected &&
          (Stream.LayoutState.early p).packets Stream.full [start,terms] ==
            full.map (fun _ => ()) do
        throw <| IO.userError "distinguish"
      if expected then
        positive := positive+1
        if let some f := full then
          if declared f.entries == 0 then noCost := noCost+1
      count := count+1
  unless noCost == positive && positive == k^n do throw <| IO.userError "tally"
  IO.println s!"{p.convention == .ordering},{k},{n},{variants.length},{count},{positive},{count-positive}"

end LSepStudy

def main : IO Unit := do
  IO.println "ordering_bit,radix,slots,states,probes,accepted,rejected"
  for c in [Convention.main,.ordering] do
    for (k,n) in [(1,1),(2,2),(2,6),(3,4),(4,3),(5,2),(17,1)] do
      LSepStudy.trial {convention := c} k n
