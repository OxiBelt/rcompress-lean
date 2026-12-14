import RCompress.StudyBase

open RCompress LZ

abbrev sum := Graph.Work.plus

def survey (replay : Bool) (name : String) (a : Buffer) : IO Unit := do
  let slots := 65536
  let g := Graph.indexed Deflate.limits a slots 32768
  let second := RunEnds.secondary g slots (by decide : 3 ≤ Deflate.limits.minLength)
  let observe (target : Graph) (i : Nat) :=
    if replay then target.meter i else target.measured second.cutoff i
  let mut base : Graph.Work := {}
  let mut alt : Graph.Work := {}
  let mut reductions := 0
  let mut increases := 0
  for i in [:a.size] do
    let old := observe g i
    let left := observe (second.first i) i
    let right := observe (second.second i) i
    let combined := sum left right
    unless combined.priced == old.priced && old.priced ≤ 256 do
      throw <| IO.userError s!"interval coverage at position {i}"
    base := sum base old
    alt := sum alt combined
    if combined.visits < old.visits then reductions := reductions+1
    if old.visits < combined.visits then increases := increases+1
  let plain := IndexModel.plain slots a.size base
  let changed := IndexModel.split slots a.size alt
  IO.println s!"{name},{a.size},{base.visits},{alt.visits},{base.compared},{alt.compared},{base.priced},{reductions},{increases},{plain},{changed}"
  (← IO.getStdout).flush

def direct (name : String) (a : Buffer) : IO Unit := do
  let slots := 65536
  let g := Graph.indexed Deflate.limits a slots 32768
  let second := RunEnds.secondary g slots (by decide : 3 ≤ Deflate.limits.minLength)
  let mut work : Graph.Work := {}
  let mut guarded := 0
  let mut hit := 0
  let mut both := 0
  for i in [:a.size] do
    let now := Graph.runWork second i
    if now.priced > 256 then throw <| IO.userError s!"too many prices at position {i}"
    work := sum work now
    if 3 ≤ second.cutoff i then
      guarded := guarded+1
      if Bellman.quick a i then hit := hit+1
      if second.cutoff i < cap g.limits a i then both := both+1
  let model := IndexModel.direct slots a.size both guarded work
  IO.println s!"{name},{a.size},{work.visits},{work.compared},{work.priced},{guarded},{hit},{both},{model}"
  (← IO.getStdout).flush

def sweep (visit : String → Buffer → IO Unit) (args : List String) : IO Unit := do
  if args.isEmpty then
    for n in [16,64,256,1024,4096] do
      visit s!"run-{n}" ((List.replicate n 0 ++ [1] : Bytes).toArray)
  for path in args do
    let a := (← IO.FS.readBinFile path).data
    visit ((System.FilePath.mk path).fileName.getD path) a

open IndexModel in
def analyze (before after : String) : Option String := do
  let label :: x := before.splitOn "," | none
  let label' :: y := after.splitOn "," | none
  let [n,u,v,c,d,p,_,_,one,two] ← x.mapM String.toNat? | none
  let [m,w,e,q,g,_,k,three] ← y.mapM String.toNat? | none
  guard (label == label' && n == m && p == q)
  let s := 65536
  guard (one == plain s n ⟨u,c,p⟩ && two == IndexModel.split s n ⟨v,d,p⟩ &&
    three == IndexModel.direct s n k g ⟨w,e,p⟩)
  let plans : List Plan :=
    [⟨"primary",one,single s n⟩,⟨"change",two,double s n⟩,⟨"guard",three,double s n⟩]
  let names := String.intercalate "+" ((IndexModel.frontier plans).map Plan.name)
  return s!"{label},{n},{single s n},{double s n},{one},{two},{three},{names}"

def compareFiles (first second : String) : IO Unit := do
  let xs := (← IO.FS.lines first).toList.tail
  let ys := (← IO.FS.lines second).toList.tail
  unless xs.length == ys.length && !xs.isEmpty do throw <| IO.userError "missing paired rows"
  IO.println "input,n,primary_cells,split_cells,primary_work,change_work,guard_work,frontier"
  for x in xs, y in ys do
    let some row := analyze x y | throw <| IO.userError s!"inconsistent counters at {x}"
    IO.println row

def main (args : List String) : IO Unit := do
  if let ["--frontier",a,b] := args then
    compareFiles a b
  else if args.head? == some "--direct" then
    IO.println "input,n,visits,comparisons,prices,guards,hits,both,model"
    sweep direct args.tail
  else
    IO.println "input,n,visits,split_visits,comparisons,split_comparisons,prices,less_at,more_at,model,split_model"
    let replay := args.head? == some "--replay"
    sweep (survey replay) (if replay then args.tail else args)
