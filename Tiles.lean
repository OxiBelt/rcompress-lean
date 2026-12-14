import RCompress.StudyBase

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

open Shared Shared.Fused in
def splitSurvey : IO Unit := do
  let modes := [Mode.explicitTag,.cacheTag,.implicitTag]
  let bounds := ((List.range 24).flatMap fun w => [2^w-1,2^w,2^w+1]) ++
    (Brotli.copies.flatMap fun b => [b.base,b.last]) ++ [65519,65520,65521,16777200]
  let menu := ((List.range 70 ++ bounds).filter (· ≥ 2)).eraseDups
  let mut total := 0
  let mut choices := #[0,0,0]
  let mut gain := 0
  let mut strict := 0
  let mut widths := 0
  let mut sameSize := 0
  for d in menu do
    for r in menu do
      if d ≤ 16777200 && d+r ≤ 16777216 then
        let plans := modes.filter fun m => decide (m.enabled r)
        let m := pick d r
        let encs := plans.map fun v => (emit v d r).length
        let lens := plans.map fun v => (raw v d r).length
        let bytes := (emit m d r).length
        unless lens.min? == some (raw m d r).length && encs.min? == some bytes &&
            plans.all (fun v => (raw v d r).length == fixed d r + cost v d r) do
          throw <| IO.userError s!"wire optimum mismatch at d={d} r={r}"
        let before := (Split.packPair d r).length
        unless bytes ≤ before && bytes ≤ 22 do throw <| IO.userError "wire regression"
        if bytes < before then strict := strict+1
        if encs.length > encs.eraseDups.length && lens.length == lens.eraseDups.length then
          sameSize := sameSize + 1
        gain := gain + before - bytes
        total := total + 1
        widths := max widths bytes
        choices := choices.modify (modes.idxOf m) (· + 1)
  IO.println s!"checked {total} fused wire minima, choices {choices}, byte-only ties {sameSize}"
  IO.println s!"shorter on {strict} pairs, {gain} bytes saved, largest chosen {widths}"

def main : IO Unit := do
  lengths
  frontiers
  splitSurvey
