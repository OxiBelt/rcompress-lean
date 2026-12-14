import RCompress.StudyBase

open RCompress Zstd Schedule Retention

structure Point where
  policy : String
  bytes : Nat
  queries : Nat
  menu : Nat
  trace : Nat
  installs : Nat
  waits : Nat
  deriving Repr

def Point.beats (a b : Point) : Bool :=
  a.bytes ≤ b.bytes && a.queries ≤ b.queries && a.menu ≤ b.menu &&
    a.trace ≤ b.trace && a.waits ≤ b.waits &&
    (a.bytes < b.bytes || a.queries < b.queries || a.menu < b.menu ||
      a.trace < b.trace || a.waits < b.waits)

def optimize (label : String) (rows : List Choice) (n : Nat) : Point :=
  let q := solve rows none
  let size := measure rows
  let menu := (rows.map (·.menu.length)).sum
  ⟨label,6+q.cost,size.1+size.2,menu,size.1,q.marks.length,n⟩

def localResult (rows : List Choice) (cap : Nat) : Point :=
  let p := Retention.quick rows none
  let menu := (rows.map (·.menu.length)).sum
  let installs := (blocks p).countP fun b => b.kind == 2 && b.payload.headD 0 % 4 == 2
  ⟨"local",6+bill p,rows.length,menu,1,installs,cap⟩

def report (file parser : String) (src : Group.Source) (n : Nat) (xs : Bytes) : IO Unit := do
  let rows := prepare pair src n xs
  let here := localResult rows (min n xs.length)
  let two := optimize "pair" rows xs.length
  let one := optimize "trained" (prepare trained src n xs) xs.length
  let whole := optimize "global" (prepare (augmented xs) src n xs) xs.length
  unless two.bytes ≤ here.bytes && two.bytes ≤ one.bytes && whole.bytes ≤ two.bytes &&
      two.queries ≤ rows.length^2 && whole.queries ≤ rows.length+3*rows.length*(rows.length-1)/2 do
    throw <| IO.userError "retention price"
  let choices := [here,one,two,whole]
  for a in choices do
    let frontier := !choices.any (·.beats a)
    IO.println s!"{file},{parser},{n},{rows.length},{a.policy},{a.bytes},{a.queries},{a.menu},{a.trace},{a.installs},{a.waits},{frontier}"
  (← IO.getStdout).flush

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  for n in [4096,32768,131072] do
    report name "identity" Group.identity n xs
    report name "greedy" (Group.greedy (min n 65536) 16) n xs

def tiny : Bytes := [0,1,0,1,0,1]

def oracle : IO Unit := do
  let alphabet : List Bytes := [tiny,[0,0,1,0,0,0],[0,2,0,1,1,1],
    [1,2,1,2,2,2],[1,1,1,1,1,1],[0,1,2,3,4,5]]
  let mut checked := 0
  let mut cases := 0
  let mut wins := 0
  let mut larger := 0
  for x in alphabet do
    for y in alphabet do
      for z in alphabet do
        let xs := x ++ y ++ z
        let rows := prepare (augmented xs) Group.identity 6 xs
        let chosen := Schedule.choose rows
        let data := render chosen
        let simple := Retention.quick rows none
        let greedy := render simple
        let price := 6 + bill chosen
        unless data.length == price && data.length ≤ greedy.length do
          throw <| IO.userError "local comparison"
        if greedy.length > price then wins := wins+1
        if (chosen.head?.map (·.item.fee)).getD 0 > (simple.head?.map (·.item.fee)).getD 0 then
          larger := larger+1
        let paths := enumerate rows none
        let mut best := none
        for a in paths do
          let bytes := render a
          unless bytes.length == 6 + bill a && Zstd.decode http xs.length bytes == some xs do
            throw <| IO.userError "wire oracle"
          best := some (min (best.getD bytes.length) bytes.length)
        unless best == some price do throw <| IO.userError "path optimum"
        checked := checked+paths.length
        cases := cases+1
  IO.println s!"{cases} three-block inputs, {checked} legal paths, {wins} wins, {larger} paid more on block one"

def summary (path : String) : IO Unit := do
  let rows := (← IO.FS.lines path).extract 1
  let mut gains := 0
  let mut extra := 0
  let mut localBest := 0
  let mut bigBest := 0
  let mut pairExample := ""
  let mut globalExample := ""
  let mut kept := Array.replicate 4 0
  for i in [:rows.size/4] do
    let mut sizes := #[]
    for j in [:4] do
      let cells := (rows[4*i+j]!.splitOn ",").toArray
      unless cells[4]! == #["local","trained","pair","global"][j]! do
        throw <| IO.userError "unexpected row order"
      let some n := cells[5]!.toNat? | throw <| IO.userError "missing count"
      sizes := sizes.push n
      if cells[11]! == "true" then kept := kept.modify j (·+1)
    let name := String.intercalate " " ((rows[4*i]!.splitOn ",").take 3)
    let left := sizes[0]! - sizes[2]!
    let right := sizes[2]! - sizes[3]!
    if 0 < left then gains := gains+1
    if 0 < right then extra := extra+1
    if left > localBest then
      localBest := left
      pairExample := name
    if right > bigBest then
      bigBest := right
      globalExample := name
  IO.println s!"{rows.size/4} workloads. Frontier counts in CSV order {kept}"
  IO.println s!"paired over local {gains}, largest {localBest} on {pairExample}"
  IO.println s!"global over paired {extra}, largest {bigBest} on {globalExample}"

def main (args : List String) : IO Unit := do
  if let ["--summary",path] := args then return ← summary path
  if args == ["--oracle"] then return ← oracle
  if args == ["--tiny"] then
    return ← (← IO.getStdout).write ⟨(tiny++tiny++tiny).toArray⟩
  IO.println "input,parser,width,blocks,policy,bytes,queries,menu,stages,installs,wait,frontier"
  for f in args do file f
