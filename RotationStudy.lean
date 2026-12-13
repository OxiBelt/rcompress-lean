import RCompress.Pipeline.GuardRefresh
import RCompress.Cost.CycleCorollary
import RCompress.Algorithms.HashGreedy

open RCompress LZ LZ.Rotate

namespace RotationStudy

/-- Use one integer per original position, so coincidental byte
    equality cannot make an overwrite appear optional. -/
def labels (w d n : Nat) : Array Nat := Id.run do
  let older := (List.range' w (d-w)).toArray
  let mut cells := older ++ (List.range w).toArray
  for _ in [:n] do
    cells := cells.push cells[cells.size-d]!
  return cells.extract (cells.size-w) cells.size

def mismatch (w c : Nat) (endAt : Array Nat) : Nat := Id.run do
  let mut changed := 0
  for i in [:w] do
    if endAt[i]! != (c+i)%w then changed := changed+1
  return changed

def data (n : Nat) := ((List.range n).map fun i => UInt8.ofNat (91*i+17+i/7)).toArray

def check (dict : Buffer) (w initial c d n : Nat) : IO Unit := do
  let h := data (initial+c)
  let partialRing := (Ring.create 0).bulk w (h.extract 0 initial)
  let s := partialRing.bulk w (h.extract initial h.size)
  let old := retain w h.toList
  let src := dict.toList ++ old
  let request := scalar src d n
  let next := Brotli.Rolling.refresh s dict w d n
  let reference := retain w (h.toList++request)
  let plans := Brotli.Rolling.guarded s dict w d n
  let fromOutput := Brotli.Rolling.immediate s dict w d request.toArray
  unless plans.retained == reference && fromOutput.retained == reference &&
      next.retained == reference && next.cells.size == reference.length &&
      next.used == reference.length do throw <| IO.userError s!"ring {w} {initial} {c} {d} {n}"

def oracle : IO Unit := do
  let dict := data 13
  let mut problems := 0
  let mut solutions := 0
  let mut shifted := 0
  let mut writes := 0
  let mut naive := 0
  for w in [1:25] do
    for d in [1:w+13] do
      for n in (List.range (2*w+11))++[3*d+7] do
        let direct := labels w d n
        let mut low := w+1
        let selected := plan w d n
        for c in [:w] do
          let count := mismatch w c direct
          unless count == cost w d n c do throw <| IO.userError "position cost"
          low := min low count
          solutions := solutions+1
          check dict w w c d n
        unless selected.cursor < w && selected.writes == low && optimum w d n == low do
          throw <| IO.userError "minimum"
        problems := problems+1
        if selected.cursor != n%w then shifted := shifted+1
        writes := writes+low
        naive := naive+min w n
  let mut cold := 0
  for w in [1:19] do
    for initial in [:w] do
      for d in [1:initial+14] do
        for n in [0,1,w-1,w,w+1,3*d+7] do
          check dict w initial 0 d n
          cold := cold+1
  IO.println s!"{problems} rotation problems, {solutions} origins, {cold} growing states, {shifted} alternate shifts"
  IO.println s!"{writes} necessary writes of {naive} baseline"

structure Work where
  name : String
  writes : Nat := 0
  tests : Nat := 0
  plans : Nat := 0
  peak : Nat := 0

def dominates (a b : Work) :=
  a.writes ≤ b.writes && a.tests ≤ b.tests && a.plans ≤ b.plans && a.peak ≤ b.peak &&
    (a.writes < b.writes || a.tests < b.tests || a.plans < b.plans || a.peak < b.peak)

def assess (key : String) (w : Nat) (ts : List Token) (xs : Buffer) : IO Unit := do
  let mut points := [Work.mk "suffix" 0 0 0 0, {name := "equal"}, {name := "all"}, {name := "test"}]
  let mut copies := 0
  let mut warm := 0
  let mut gains := 0
  let mut exact := 0
  let mut s := Ring.create 0
  let mut pos := 0
  for t in ts do
    match t with
    | .lit b => s := s.bulk w #[b]
    | .copy d n =>
      let full := w ≤ pos
      let q := if full then optimum w d n else min w n
      let benefit := full && profitable w d n
      if (q < min w n) != benefit then throw <| IO.userError "admission"
      let output := (Brotli.Rolling.freeze s #[] d).pull 0 n
      unless output == xs.extract pos (pos+n) do throw <| IO.userError "replay"
      s := Brotli.Rolling.immediate s #[] w d output
      if full then warm := warm+1
      if d == w then exact := exact+1
      if benefit then gains := gains+1
      copies := copies+1
      points := points.map fun z =>
        let usePlan := full && (z.name == "all" || z.name == "test" && benefit ||
            z.name == "equal" && d == w)
        let checks := if full then (if z.name == "test" then 2 else if z.name == "equal" then 1 else 0) else 0
        { z with
          writes := z.writes + (if usePlan then q else min w n)
          tests := z.tests+checks, plans := z.plans + usePlan.toNat,
          peak := max z.peak (if usePlan then q else 0) }
    pos := pos+t.size
  unless pos == xs.size && s.retained == retain w xs.toList do throw <| IO.userError "refresh"
  for z in points do
    let keep := !(points.any (dominates · z))
    IO.println s!"{key},{w},{xs.size},{copies},{warm},{exact},{gains},{z.name},{z.writes},{z.tests},{z.plans},{z.peak},{keep}"

def header := "file,profile,capacity,bytes,copies,full,exactDistance,improved,policy,copyWrites,tests,plans,scratch,frontier"

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).data
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println header
  for (label,w,minMatch,cap) in [("deflate",32768,3,258),("zstd-inclusive",1024,3,1024),
      ("zstd-inclusive",32768,3,32768),("zstd-inclusive",262144,3,131072),
      ("brotli",1008,4,16777216),("brotli",2032,4,16777216),("brotli",4080,4,16777216),
      ("brotli",65520,4,16777216),("brotli",4194288,4,16777216)] do
    let ts := Graph.encode ⟨w,minMatch,cap⟩ 65536 8 [] xs.toList
    assess s!"{name},{label}" w ts xs

def fixtures : IO Unit := do
  IO.println header
  for w in [1008,32768] do
    for d in [1,w/2,w/2+1,w-5,w-1,w] do
      let seed := data w
      for n in [258,w/2,w-7,w+1,3*d+7] do
        let ts := seed.toList.map Token.lit ++ [.copy d n]
        let xs := appendCopy seed d n
        assess s!"{d}-{n},local" w ts xs

end RotationStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => RotationStudy.oracle
  | ["--examples"] => RotationStudy.fixtures
  | [path] => RotationStudy.file path
  | _ => throw <| IO.userError "RotationStudy --oracle | --examples | file"
