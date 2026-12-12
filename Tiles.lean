import RCompress

/-! Run-length census. Construct a forward table by adding each complete
    command's output, with the alternative of ending at its insertion.
    This oracle does not use the modular predicate or inverse search. -/
open RCompress Brotli Uniform

def forward (limit : Nat) : Array Nat := Id.run do
  let mut table := Array.replicate (limit+1) (limit+1)
  for i in [1:6] do
    for j in [2:10] do
      let mut done := 0
      let mut commands := 0
      for _ in [:limit+1] do
        if done > limit then break
        table := table.modify done (min commands)
        table := table.modify (done + i) (min (commands+1))
        done := done + i + j
        commands := commands+1
  return table

def lengths : IO Unit := do
  let top := 360360
  let expected := forward top
  let mut misses := 0
  let mut probes := 0
  let mut first := 0
  let mut savings := 0
  let mut shorter := 0
  for n in [1:top+1] do
    let pick := Tile.best n
    let count := (pick.map (fun t => t.count n)).getD (top+1)
    unless count == (expected[n]?).getD 0 do throw <| IO.userError s!"forward mismatch {n}"
    match pick with
    | none =>
      unless Tile.gap n do throw <| IO.userError s!"false gap {n}"
      misses := misses + 1
      if first == 0 then first := n
      probes := probes + 12
    | some t =>
      unless t.feasible n && !decide (Tile.gap n) do throw <| IO.userError s!"bad tile {n}"
      probes := probes + 15 - t.span
      let single := (77+4*extra n+(Wire.Band.selected Brotli.inserts n).width)/8
      let tiled := if n ≤ 65536 then 9 else 10
      savings := savings + single - tiled
      if single > tiled then shorter := shorter+1
  IO.println s!"checked {top} lengths, {misses} gaps, first {first}, {probes} probes"
  IO.println s!"strictly shorter on {shorter} lengths, {savings} bytes saved over single insert"
  let mut total := 0
  for m in Tile.misses do
    total := total + 1 + (16777216-m)/360360
  IO.println s!"legal lengths with fallback {total}, tiled {16777216-total}"
  unless misses == 60 && first == 5039 do throw <| IO.userError "wrong exceptions"

def prices : List (String × Tile.Price) := [
  ("literal-heavy",⟨20,4,2,8,1,1⟩), ("copy-heavy",⟨20,4,2,1,8,1⟩),
  ("dispatch-heavy",⟨20,32,8,1,1,1⟩)]

def frontiers : IO Unit := do
  let mut cases := 0
  IO.println "model,n,tile_i,tile_j,commands,wire_bytes,work,history"
  for n in List.range 1025 ++ [5039,65536,65537,1048576,1048577,16777216] do
    let all := Tile.menu.filter fun a => a.fits n
    for (label,price) in prices do
      let reduced := Tile.reduced price n
      let baseline := frontier (all.map (Tile.charge price n))
      let got := frontier (reduced.map (Tile.charge price n))
      unless got.all (fun x => baseline.contains x) && baseline.all (fun x => got.contains x) do
        throw <| IO.userError s!"wrong frontier on {n} and {label}"
      cases := cases + 1
      if [256,1024,65536,65537,16777216].contains n then
        for c in got do
          let some a := reduced.find? (fun a => Tile.charge price n a == c)
            | throw <| IO.userError "no witness"
          IO.println s!"{label},{n},{a.i},{a.j},{a.count n},{c.bits/8},{c.rounds},{c.history}"
  IO.println s!"checked {cases} priced tile frontiers"

def main : IO Unit := do
  lengths
  frontiers
