import RCompress.Formats.Zstd.Templates.Schedule.Robust.DistinctMaximum

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def lists : Nat → List (List State)
  | 0 => [[]]
  | n+1 => (lists n).flatMap (fun xs => ([none,some 0,some 48,some 240] : List State).map (·::xs))

def main : IO Unit := do
  IO.println "length,tests,tied,naiveSecondErrors"
  for n in [:7] do
    let mut ties := 0
    let mut wrong := 0
    let mut trials := 0
    for xs in lists n do
      for k in [:4] do
        let f : State → Nat := fun q => ((q.map Fin.val).getD 42+k*k)%7
        let p := rank f xs
        let ys := none::xs
        let costs := (ys.map f).mergeSort |>.reverse
        let other := (ys.filter (· != p.lead)).map f
        unless ys.contains p.lead && costs[0]? == some p.height && f p.lead == p.height &&
            other.foldl max 0 == p.next do throw <| IO.userError "rank"
        if p.height == p.next then ties := ties+1
        if costs[1]?.getD 0 != p.next then wrong := wrong+1
        trials := trials+1
    IO.println s!"{n},{trials},{ties},{wrong}"
