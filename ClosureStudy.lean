import RCompress.Algorithms.Demand.DemandPrepare
import RCompress.Algorithms.HashGreedy
import RCompress.Formats.Deflate.Tables

open RCompress LZ LZ.Demand

namespace ClosureStudy

def traces (b : Nat) : Nat → List (List Token)
  | 0 => [[]]
  | m+1 =>
    let alts := List.range' 1 (min (m+1) 4) |>.flatMap fun k =>
      (List.range' 1 (min b 5)).map fun d => Token.copy d k
    (.lit 0 :: alts).flatMap fun t =>
      (traces (b+t.size) (m+1-max 1 t.size)).map (t :: ·)
termination_by n => n
decreasing_by omega

/-- Dense oracle. Build a bit mask of immediate predecessors of every
    position, enumerate all closed sets, intersect the covering ones. -/
def graph (cap b : Nat) (ts : List Token) := Id.run do
  let mut edges := Array.replicate (b+1) 0
  for t in ts do
    let i := edges.size-1
    for n in [1:t.size+1] do
      let mut mask := 1 <<< i
      if let .copy d _ := t then
        mask := mask ||| (1 <<< (i-d))
        if d > cap then mask := mask ||| (1 <<< (i-d+n%d))
      edges := edges.push mask
  return edges

def closed (g : Array Nat) (v : Nat) := Id.run do
  for i in [:g.size] do
    if v.testBit i && v &&& g[i]! != g[i]! then return false
  return true

def mask (indices : List Nat) := indices.foldl (fun m i => m ||| (1 <<< i)) 0

def oracle : IO Unit := do
  let p := Limits.mk 5 1 4
  let mut cases := 0
  let mut shapes := 0
  for b in [:3] do
    for m in [:6-b] do
      let h : Bytes := List.replicate b 0
      for ts in traces b m do
        unless LZ.decode p h ts == some (List.replicate m 0) do throw <| IO.userError "trace"
        if m > 0 && (prepare p 0 b (m-1) ts).isSome then throw <| IO.userError "limit"
        shapes := shapes+1
        for cap in [0,2,4] do
          let g := graph cap b ts
          let sets := List.range (2^g.size)
          let family := sets.filter (closed g)
          for goals in sets do
            let wanted := (List.range g.size).filter goals.testBit
            let actual := solve cap b ts (Std.TreeSet.ofList wanted)
            let least := family.foldl (fun v w => if (w &&& goals) == goals then v &&& w else v)
              (2^g.size-1)
            unless (mask actual.need.toList ||| mask actual.writes) == least &&
                actual.writes.eraseDups.length == actual.plan.length do
              throw <| IO.userError "nonminimal"
            cases := cases+1
  for ts in [[Token.copy 0 1],[.copy 2 1],[.copy 1 5],[.copy 1 0],
      [.lit 1,.copy 3 4],[.lit 1,.lit 1,.lit 1,.lit 1,.lit 1,.copy 6 1]] do
    unless (prepare p 0 1 100 ts).isNone && (LZ.decode p [0] ts).isNone do
      throw <| IO.userError "invalid"
  IO.println s!"{shapes} token shapes, {cases} exact closures, 6 refusals"

def measure (h n : Nat) (ts : List Token) (cap : Nat) : IO (Nat × Nat × Nat) := do
  let some (endAt,s) := prepare Deflate.limits cap h n ts | throw <| IO.userError "invalid"
  let mut reads := 0
  let mut work := 0
  for q in s.plan do
    reads := reads+(q.needs cap).length
    work := work+1
  unless endAt == h+n && ts.length ≤ work && work ≤ n && s.need.size ≤ min h 32768+1 do
    throw <| IO.userError "bounds"
  return (work,reads,s.need.size)

def report (path : String) (h n : Nat) (ts : List Token) : IO Unit := do
  let mut row := s!"{path},{h},{n},{ts.length}"
  let mut prev := (n,h+1)
  for cap in [0,2,4] do
    let (w,r,s) ← measure h n ts cap
    unless w ≤ prev.1 && s ≤ prev.2 do throw <| IO.userError "monotonicity"
    row := row++s!",{w},{r},{s}"
    prev := (w,s)
  IO.println row
  (← IO.getStdout).flush

end ClosureStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then ClosureStudy.oracle
  else
    IO.println "input,history,n,tokens,jobs0,reads0,seed0,jobs2,reads2,seed2,jobs4,reads4,seed4"
    if args.isEmpty then
      for l in [3,4,16,64,258] do
        for d in [1,l,l+1] do
          let m := 2*l
          ClosureStudy.report s!"size{l}-d{d}" d (l*m) (List.replicate m (.copy d l))
    for path in args do
      let xs := (← IO.FS.readBinFile path).toList
      ClosureStudy.report ((System.FilePath.mk path).fileName.getD path) 0 xs.length
        (Graph.encode Deflate.limits 65536 16 [] xs)
