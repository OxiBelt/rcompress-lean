import RCompress.Formats.Zstd.Templates.Schedule.RouteCredit

open RCompress Zstd.Templates.Schedule

def bill (s : State) : List Origin → Nat
  | [] => 0
  | a::as => charge s a+bill (some a) as

def main : IO Unit := do
  IO.println "start,credit,comparisons,largest_increase"
  let starts := none :: (List.finRange 241).map some
  let alternatives : List State := [none,some 0,some 1,some 48,some 120,some 240]
  for s in starts do
    let mut peak := 0
    for a in List.finRange 241 do
      let line := [a,1,4,4,83,240]
      let before := bill s line
      for t in alternatives do
        let extra := bill t line-before
        unless extra ≤ credit s do throw <| IO.userError "transfer"
        peak := max peak extra
    unless peak == credit s do throw <| IO.userError "sharp"
    let label := s.map (fun a => toString a.val) |>.getD "-"
    IO.println s!"{label},{credit s},{241*alternatives.length},{peak}"
