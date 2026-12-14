import RCompress.StudyBase

open RCompress PrefixCode PrefixCode.PM Zstd.Huffman

structure Row where
  lens : List Nat
  header : Nat
  deriving Repr

def catalog (ids : List Nat) : List Row := Id.run do
  let mut rows := []
  for widths in vectors 3 4 do
    if area 3 widths == 8 then
      let all := (ids.zip widths).foldl (fun a p => a.set p.1 p.2)
        (List.replicate (ids.getLast!+1) 0)
      let d := Training.top all
      let w := Training.spell all d
      let bytes := Dyadic.send w
      if finish w == some (all,d) && readWeights bytes == some (w,[]) then
        rows := ⟨widths,bytes.length⟩ :: rows
  return rows

def price (xs : List Nat) (a : Row) := 3+a.header+pathCost xs a.lens/8+1

def compareBooks (ids : List Nat) (samples : List (List Nat × List Nat)) : IO Unit := do
  let rows := catalog ids
  unless rows.length == 13 do throw <| IO.userError "shape count"
  let mut improved := 0
  let mut edgeWins := 0
  let mut sameShape := 0
  let mut full := 0
  let mut misses := 0
  let mut worst := 0
  let mut strict := 0
  let mut cases := 0
  let mut witness := "-"
  let mut baselineBytes := 0
  let mut repaired := 0
  let mut oracle := 0
  for (weights,trained) in samples do
    let some baseline := rows.find? (·.lens == trained)
      | throw <| IO.userError "absent trained tree"
    let some best := rows.minOn? (price weights)
      | throw <| IO.userError "no optimum"
    unless rows.all (fun r => pathCost weights baseline.lens ≤ pathCost weights r.lens) do
      throw <| IO.userError "payload regression"
    let store := weights.sum + if weights.sum < 32 then 1 else 2
    let gap := min store (price weights baseline) - min store (price weights best)
    let transfer := rows.filter fun r => (List.range 4).any fun i =>
      (trained.set i trained[3]!).set 3 trained[i]! == r.lens
    let some neighbor := transfer.minOn? (price weights)
      | throw <| IO.userError "missing original"
    unless price weights best ≤ price weights neighbor && price weights neighbor ≤ price weights baseline do
      throw <| IO.userError "exchange ordering"
    baselineBytes := baselineBytes + min store (price weights baseline)
    repaired := repaired + min store (price weights neighbor)
    oracle := oracle + min store (price weights best)
    if min store (price weights neighbor) < min store (price weights baseline) then
      improved := improved+1
    if min weights.sum (1+price weights best) < min weights.sum (1+price weights baseline) then
      full := full+1
    if 0 < gap then
      let optimal := rows.filter fun r => price weights r == price weights best
      if optimal.any (fun r => r.lens.mergeSort == trained.mergeSort) then
        sameShape := sameShape+1
      if optimal.any (fun r => (List.range 4).any fun j =>
          ids[3]! ≤ ids[j]! + 2 && (List.range 4).any fun i =>
            (trained.set i trained[j]!).set j trained[i]! == r.lens) then
        edgeWins := edgeWins+1
      if worst < gap then
        witness := String.intercalate "-" (weights.map toString)
        worst := gap
      if rows.all (fun r => price weights best < price weights r ||
          pathCost weights baseline.lens < pathCost weights r.lens) then strict := strict+1
      misses := misses+1
    cases := cases+1
  let key := String.intercalate "-" (ids.map toString)
  IO.println s!"{key},{cases},{baselineBytes},{repaired},{oracle},{misses},{strict},{worst},{improved},{full},{edgeWins},{sameShape},{witness}"

def totals (file : String) : IO Unit := do
  let rows := (← IO.FS.lines file).extract 1
  let mut counts := Array.replicate 11 0
  let mut largest := 0
  let mut highs := 0
  for row in rows do
    let fields := (row.splitOn ",").toArray
    unless fields.size == 13 do throw <| IO.userError "expected LiteralStudy CSV"
    for i in [:11] do
      let some n := fields[i+1]!.toNat? | throw <| IO.userError "bad count"
      counts := counts.modify i (·+n)
      if i == 6 then
        largest := max largest n
        if n > 0 then highs := highs+1
  IO.println s!"{rows.size} supports, {highs} with misses, {counts[0]!} cases"
  IO.println s!"bytes trained {counts[1]!}, exchange {counts[2]!}, oracle {counts[3]!}"
  IO.println s!"misses {counts[4]!}, strict {counts[5]!}, largest {largest}, exchanges {counts[7]!}, blocks {counts[8]!}"
  IO.println s!"single edge swaps {counts[9]!}, arbitrary reassignments {counts[10]!}"

def main (args : List String) : IO Unit := do
  if let ["--totals",file] := args then return ← totals file
  let samples := (vectors 8 4).map fun values =>
    let weights := values.map fun x => 2^(x-1)
    (weights,dense weights 11)
  IO.println "symbols,cases,trained_bytes,exchange_bytes,oracle_bytes,misses,strict,max_gap,exchange_wins,block_wins,edge_wins,permutation_wins,first_at_max"
  let highs := if args == ["--quick"] then [3,120,127,128,129,255] else List.range' 3 253
  for high in highs do
    compareBooks [0,1,2,high] samples
    if high > 3 then
      compareBooks [0,1,high-1,high] samples
      compareBooks [0,high-2,high-1,high] samples
