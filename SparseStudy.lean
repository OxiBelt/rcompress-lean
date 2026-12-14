import RCompress.StudyBase

open RCompress Zstd Huffman

/-- Independent small-domain oracle. Materialize every normalized
    integer distribution and serialize the two-state words directly. -/
def strings {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 =>
    let tails := strings alphabet n
    alphabet.flatMap fun x => tails.map (x :: ·)

def allTables (d n : Nat) :=
  let entries : List Int := [0,-1,1,2,4,8,16] ++ if d == 6 then [32] else []
  ((List.range' 1 n).flatMap (strings entries)).filterMap fun f =>
    if f.getLast? != some 0 && (f.map Int.natAbs).sum == 2^d then
      let desc : FSE.Description := ⟨d,f⟩
      some (desc.bytes,FSE.build d f)
    else none

def oracle : IO Unit := do
  let mut tests := 0
  let mut words := 0
  let mut misses := 0
  for d in [5,6] do
    let tables := allTables d 4
    for n in [2,3,4] do
      for ws in strings (List.range 4) n do
        let events := (FSE.Sparse.wants ws).take 4
        let mut least := 128
        for (desc,t) in tables do
          if let some word := writeDuo t ws then
            let body := desc ++ word
            let data := Wire.little 1 body.length ++ body
            unless readWeights data == some (ws,[]) do throw <| IO.userError "rejected oracle"
            least := min least body.length
            words := words+1
        let exact := FSE.Sparse.train true d events
        let near := FSE.Sparse.train false d events
        let total := (exact.map (FSE.Sparse.Label.price d)).getD 128
        let approx := (near.map (FSE.Sparse.Label.price d)).getD 128
        let reduced := FSE.Sparse.Frontier.best d events
        let pruned := (reduced.map (FSE.Sparse.Label.price d)).getD 128
        unless pruned == least && total == least && total ≤ approx && approx ≤ total + 1 do
          throw <| IO.userError s!"oracle {d}, {ws} {least} {total} {approx}"
        if approx > total then misses := misses+1
        tests := tests+1
    IO.println s!"log {d}, {tables.length} normalized tables with at most four symbols"
  IO.println s!"{tests} optimization problems, {words} valid wires, {misses} rounded misses"

open RCompress.Zstd.FSE.Sparse

def trace (p : Bool) (d : Nat) (events : List Demand) : Nat × Nat × Option Label := Id.run do
  let mut cost := 0
  let mut peak := 1
  let mut row := [assess d [] []]
  for e in events.reverse do
    cost := cost + row.length * (choices d e).length
    row := Buckets.compact (policy p d) (candidates d e row)
    peak := max peak row.length
  let final := (row.filter (·.total == 2^d)).minOn? (Label.price d)
  return (cost,peak,final)

def evaluate (name parser : String) (idx : Nat) (xs : Bytes) : IO Unit := do
  unless Training.varied xs do return
  let b := Training.book xs
  let ws := weights b
  let events := wants ws
  let before := Training.emit b
  let mut results := #[]
  for p in [false,true] do
    let (a,n,r) := trace p 5 events
    let (b,m,s) := trace p 6 events
    unless n ≤ (policy p 5).slots && m ≤ (policy p 6).slots do throw <| IO.userError "row oversize"
    let plans := (if ws.length ≤ 128 then [Plan.direct] else []) ++
      (if ws.length < 2 then [] else [r.map (Plan.coded 5),s.map (Plan.coded 6)].filterMap id)
    let some best := plans.minOn? (Plan.price ws) | throw <| IO.userError "missing fallback"
    let data := best.write ws
    unless data.length == 1+Plan.price ws best && readWeights data == some (ws,[]) do
      throw <| IO.userError "bad preview"
    let (level,used,minus) := match best with
      | .direct => (0,0,0)
      | .coded d q =>
        let f := distribution d q.tags
        (d,(f.filter (· != 0)).length,f.count (-1))
    results := results.push (data.length,a+b,max n m,level,used,minus)
  let near := results[0]!
  let exact := results[1]!
  unless exact.1 ≤ before.length && exact.1 ≤ near.1 && near.1 ≤ exact.1+1 do
    throw <| IO.userError "over budget"
  let (z,u,peak,log,active,neg) := exact
  let (alt,v,vpeak,_,_,_) := near
  IO.println s!"{name},{parser},{idx},{xs.length},{ws.length},{before.length},{alt},{z},{v},{u},{vpeak},{peak},{log},{active},{neg}"

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  let mut left := xs
  for i in [:Group.turns xs 131072 + 1] do
    let (input,tail) := left.splitAt 131072
    left := tail
    evaluate name "identity" i input
    evaluate name "greedy" i (Group.literals (Group.greedy 65536 16) input)
    evaluate name "dp" i (Group.literals (Estimate.source 258 65536 16) input)
    (← IO.getStdout).flush

def summary (path : String) : IO Unit := do
  let rows := (← IO.FS.lines path).extract 1
  let mut total := Array.replicate 12 0
  let mut saves := 0
  let mut one := 0
  let mut six := 0
  let mut neg := 0
  let mut witness := ""
  IO.println "input,parser,block,mode,bytes,extensions,peak_labels,frontier"
  for row in rows do
    let data := row.splitOn ","
    let key := String.intercalate "," (data.take 3)
    let some numbers := (data.drop 3).mapM String.toNat? | throw <| IO.userError "bad count"
    let a := numbers.toArray
    unless a.size == 12 do throw <| IO.userError "bad row"
    total := total.mapIdx fun i n => n+a[i]!
    if a[4]! < a[2]! then saves := saves+1
    if a[4]! < a[3]! then
      if one == 0 then witness := key
      one := one+1
    if a[9]! == 6 then six := six+1
    if 0 < a[11]! then neg := neg+1
    let triples : List (String × Nat × Nat × Nat) :=
      [("dense",a[2]!,0,0),("near",a[3]!,a[5]!,a[7]!),("exact",a[4]!,a[6]!,a[8]!)]
    for (mode,z,t,p) in triples do
      let gone := triples.any fun (_,u,v,w) =>
        u ≤ z && v ≤ t && w ≤ p && (u < z || v < t || w < p)
      IO.println s!"{key},{mode},{z},{t},{p},{!gone}"
  IO.eprintln s!"{rows.size} books, {saves} improvements, {one} near misses, {six} log-six, {neg} with negative counts"
  IO.eprintln s!"bytes {total[2]!} {total[3]!} {total[4]!}, extensions {total[5]!} {total[6]!}, first miss {witness}"

def hunt : Option (Nat × Nat × Plan × Plan) := Id.run do
  for j in [1:100] do
    let xs := ((List.range 73).flatMap fun i =>
      List.replicate (1+((j+3)*i*(i+17))%65) (UInt8.ofNat (i+19))) ++ [UInt8.ofNat (100+j)]
    let b := Training.book xs
    let w := weights b
    let l := choose true w
    let r := choose false w
    if Plan.price w l < Plan.price w r then return some (j,(Training.emit b).length,l,r)
  return none

def main (args : List String) : IO Unit := do
  if args == ["--hunt"] then return ← IO.println (repr hunt)
  if let ["--frontier",path] := args then return ← summary path
  if args == ["--oracle"] then return ← oracle
  IO.println "input,parser,block,literals,weights,dense,near,exact,near_trials,exact_trials,near_peak,exact_peak,log,active,negative"
  for path in args do file path
