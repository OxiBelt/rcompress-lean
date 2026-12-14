import RCompress.StudyBase

open RCompress Zstd Schedule Retention

structure Point where
  name : String
  reads : Nat
  ideals : Nat
  cache : Nat
  probes : Nat

def Point.better (a b : Point) : Bool :=
  a.reads ≤ b.reads && a.ideals ≤ b.ideals && a.cache ≤ b.cache && a.probes ≤ b.probes &&
    (a.reads < b.reads || a.ideals < b.ideals || a.cache < b.cache || a.probes < b.probes)

def light (g : Schedule.Guide) : Schedule.Guide := ⟨g.row,0,fun _ => Nat.zero_le _⟩

def signature (q : Quote Schedule.Tree Schedule.Write) :=
  (q.cost,q.wait,q.marks.map fun (a,k) => (a.state.map (fun (b : Huffman.Book) => (b.depth,b.widths)),a.item.fee,k))

def inspect (file name : String) (src : Group.Source) (xs : Bytes) (n : Nat) : IO Unit := do
  let books := Schedule.trained xs
  let common := books.head?.map Seed.book
  let menu := fun ys => Schedule.pair ys ++ books
  let strong := setup true menu src n xs
  let weak := strong.map light
  let stages := strong.length
  let rows := strong.map Cut.Guide.row
  let base := solve rows none
  let calls := measure rows
  let total := calls.1+calls.2
  let mut points : Array Point := #[⟨"eager",total,0,0,0⟩]
  for (mode,cached,useFloor) in [("limit",false,false),("cache",true,false),
      ("floor",false,true),("both",true,true)] do
    let key := if cached then common else none
    let gs := if useFloor then strong else weak
    let (candidate,hits) := Cut.query gs key none
    unless signature base == signature candidate && hits ≤ total+if key.isSome then stages else 0 do
      throw <| IO.userError "visit budget or trace"
    points := points.push ⟨mode,hits,if useFloor then stages else 0,if cached then 1 else 0,0⟩
  let key := Cut.route strong common none
  let (guarded,filtered) := Cut.query strong key none
  unless signature base == signature guarded && filtered ≤ total do
    throw <| IO.userError "cache bound"
  let probes := (rows.map (·.menu.length)).sum
  points := points.push ⟨"guarded",filtered,stages,if key.isSome then 1 else 0,probes⟩
  for p in points do
    let keep := !points.any (·.better p)
    IO.println s!"{file},{name},{n},{stages},{base.cost+6},{p.name},{p.reads},{p.ideals},{p.cache},{p.probes},{keep}"
  (← IO.getStdout).flush

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let filename := (System.FilePath.mk path).fileName.getD path
  for n in [4096,32768,131072] do
    inspect filename "identity" Group.identity xs n
    inspect filename "greedy" (Group.greedy (min n 65536) 16) xs n

def report (path : String) : IO Unit := do
  let data := (← IO.FS.lines path).extract 1
  let modes := #["eager","limit","cache","floor","both","guarded"]
  unless data.size % modes.size == 0 do throw <| IO.userError "incomplete study"
  for m in [:modes.size] do
    let mut total := 0
    let mut better := 0
    let mut worse := 0
    let mut retained := 0
    for w in [:data.size/modes.size] do
      let first := (data[w*modes.size]!.splitOn ",").toArray
      let here := (data[w*modes.size+m]!.splitOn ",").toArray
      unless first.extract 0 5 == here.extract 0 5 && here[5]! == modes[m]! do
        throw <| IO.userError "different workload or size"
      let some a := first[6]!.toNat? | throw <| IO.userError "first count"
      let some b := here[6]!.toNat? | throw <| IO.userError "next count"
      if b < a then better := better+1
      if a < b then worse := worse+1
      if here[10]! == "true" then retained := retained+1
      total := total+b
    IO.println s!"{modes[m]!}, visits {total}, fewer {better}, extra {worse}, frontier {retained}"

def main (args : List String) : IO Unit := do
  if let ["--summary",path] := args then return ← report path
  IO.println "input,parser,width,blocks,bytes,mode,visits,ideals,common,probes,frontier"
  for path in args do file path
