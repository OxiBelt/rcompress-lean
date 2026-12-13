import RCompress.Algorithms.TicketEngine
import RCompress.Cost.OnlineProof
import RCompress.Experiments.PushWitness
open RCompress Wire Brotli Brotli.Encode
namespace Pricing
open Encode.Optimal

def available (n m key i : Nat) :=
  if m = 0 then some 0
  else if m = 1 then some 1
  else if (i + key) % (m+3) = 0 then none else some ((n*i+key)%9)

def prices (m : Nat) : Rates := ⟨available 3 m 1,available 7 m 3⟩

def inverseByTrial (p : Distances) (r : Recent) (d k : Nat) : Option Nat := do
  let first := p.resolve r k 0
  let delta := if k < p.afterDirect then 0 else (d-first)/p.scale
  guard (delta < 2^p.bits k && p.resolve r k delta == d)
  return k

/-- Enumerate all actual integer command tags. Test every explicit
    distance by the forward resolver, using the slope of its band. -/
def edges (mode : Config) (f : Rates) (r : Recent) (q : Phrase) : List (Recent × Nat) := Id.run do
  let mut out := []
  let p := mode.params
  for tag in [:704] do
    let src := inserts[insertIndex tag]!
    if q.literals.length < src.base || src.last < q.literals.length then continue
    let some base := f.commands tag | continue
    let dst := copies[copyIndex tag]!
    let bits := base+src.width+dst.width
    match q with
    | .tail _ => out := (r,bits) :: out
    | .back _ d n =>
      if n < dst.base || dst.last < n then continue
      if tag < 128 then
        if d == r.last then out := (r,bits) :: out
      else
        for i in [:p.alphabet] do
          let some fee := f.distances i | continue
          if (inverseByTrial p r d i).isSome then
            out := (r.record i d,bits+fee+p.bits i) :: out
  return out

def enumerate (mode : Config) (f : Rates) (r : Recent) : List Phrase → List Nat
  | [] => [0]
  | q::qs =>
    (edges mode f r q).flatMap fun (next,cost) =>
      (enumerate mode f next qs).map (cost+·)

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tails := words n
    [4,5,11].flatMap fun d => tails.map (d::·)

def convert (ds : List Nat) (long : Bool) :=
  ds.zipIdx.map fun (d,i) =>
    Phrase.back (List.replicate (if long then 10 else i) 65) d (if long then 70 else 3)

def oracle : IO Unit := do
  let mut problems := 0
  let mut paths := 0
  let mut rejected := 0
  for mode in [Config.mk 0 0,Config.mk 3 15] do
    for scheme in [:5] do
      let p := prices scheme
      for depth in [:5] do
        for ds in words depth do
          for long in [false,true] do
            let suffixes := if ds.length ≤ 2 then [[],[Phrase.tail [7]],[.tail (List.replicate 10 8)]] else [[]]
            for tail in suffixes do
              let ps := convert ds long ++ tail
              let cases := enumerate mode p {} ps
              let got := (run mode p {} ps).map Answer.amount
              unless got == cases.min? && (online mode p {} ps).map Answer.amount == got &&
                  ((Burst.engine 1).eval mode p {} ps).map Answer.amount == got do
                throw <| IO.userError s!"cost disagreement {ds} {scheme} {long} {got} {cases.min?}"
              problems := problems+1
              paths := paths+cases.length
              if cases.isEmpty then rejected := rejected+1
  IO.println s!"{problems} schedules, {paths} legal paths, {rejected} infeasible"

/-- All paths reaching the same actual tuple have the same suffix
    options. Retain their multiplicity and minimum prefix amount. -/
structure Cell where
  state : Recent
  cost : Nat
  paths : Nat

def addPath (x : Cell) : List Cell → List Cell
  | [] => [x]
  | y::ys =>
    if x.state == y.state then ⟨y.state,min x.cost y.cost,x.paths+y.paths⟩::ys
    else y::addPath x ys

def exact (m : Config) (p : Rates) (r : Recent) (ps : List Phrase) := Id.run do
  let mut row := [Cell.mk r 0 1]
  for q in ps do
    let mut next := []
    for x in row do
      for (t,cost) in edges m p x.state q do
        next := addPath ⟨t,x.cost+cost,x.paths⟩ next
    row := next
  return ((row.map Cell.cost).min?,(row.map Cell.paths).sum)

def bursts : IO Unit := do
  let mut cases := 0
  let mut paths := 0
  let mut rejected := 0
  let mut ties := 0
  let histories : List Recent := [{},⟨4,4,4,4⟩,⟨4,3,11,4⟩,⟨4,6,4,11⟩,⟨700,696,701,702⟩]
  for mode in [Config.mk 0 0,Config.mk 1 15,Config.mk 2 5,Config.mk 3 15] do
    for scheme in [:6] do
      let p := prices scheme
      for r in histories do
        for n in [0,1,2,3,4,5,6,7,8,17,33] do
          for pattern in [:3] do
            let ps := (List.range n).map fun j =>
              let long := pattern == 1 || (pattern == 2 && j%3 == 2)
              Phrase.back (List.replicate (if long then 11 else j%5) 65) r.last
                (if long then 100+j else 2+j%7)
            let ps := ps ++ [.back [] r.third 3,.back [9] (r.last+1) 7,.tail [7]]
            let (cost,num) := exact mode p r ps
            let plain := run mode p r ps
            let fast := (Burst.engine 1).eval mode p r ps
            let test := (Burst.engine 5).eval mode p r ps
            unless fast == (Burst.Columns.accelerated 1).eval mode p r ps do
              throw <| IO.userError "shared tickets"
            unless [plain,fast,test].all (fun x => x.map Answer.amount == cost) do
              throw <| IO.userError s!"burst {repr mode} {scheme} {repr r} {n} {pattern} {cost}"
            if plain != fast then ties := ties+1
            cases := cases+1
            paths := paths+num
            if num == 0 then rejected := rejected+1
  IO.println s!"{cases} run problems, {paths} paths, {rejected} infeasible, {ties} changed minima"

def put (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name,wire) in [("local",Surprise.localBits),("push",Surprise.savedBits)] do
    IO.FS.writeBinFile (dir / (name++".br")) ⟨wire.toArray⟩
    IO.FS.writeBinFile (dir / (name++".bin")) ⟨Surprise.source.toArray⟩
    IO.println s!"{name} {wire.length} bytes {wire}"

def detail := "file,minimum,depth,seed,pass,phrases,baseBits,frozenBits,trainedBits,keptBits,baseBytes,frozenBytes,trainedBytes,keptBytes,changes,codesAdded,codesRemoved"

def active (x : Candidate) :=
  let commands := x.packets.map Packet.tag
  let distances := distEvents x.packets
  let a := PrefixCode.histogram 704 commands
  let b := PrefixCode.histogram x.mode.params.alphabet distances
  (a++b).map (fun v => decide (v > 0))

def changes (left right : List Packet) :=
  (left.zip right).countP fun (a,b) =>
    a.index != b.index || a.copyLength != b.copyLength || a.implicitDistance != b.implicitDistance

def comparison (name : String) (minimum depth n : Nat) (source : String) (ps : List Phrase)
    (seed : List Packet) : IO Unit := do
  let some first := train .sweep {} seed | throw <| IO.userError "missing plan"
  let mut current := Candidate.mk {} seed first
  for i in [1:9] do
    let some frozen := refinePlan {} current.books ps | throw <| IO.userError "no recoloring"
    let some update := refit .sweep frozen | throw <| IO.userError "retraining"
    let winner := prefer frozen update
    let before := current.price 22 n
    let after := winner.price 22 n
    let fields := frozen.price 22 n
    let fresh := update.price 22 n
    let altered := changes current.packets frozen.packets
    let pairs := (active current).zip (active frozen)
    let gained := pairs.countP fun (a,b) => !a && b
    let lost := pairs.countP fun (a,b) => a && !b
    let size := winner.bytes 22 n
    unless (winner.put 22 n).length == size && fields ≤ before && after == min fields fresh &&
        current.books.literals.total == update.books.literals.total do
      throw <| IO.userError s!"pass mismatch {name} {i}"
    IO.println s!"{name},{minimum},{depth},{source},{i},{ps.length},{before},{fields},{fresh},{after},{current.bytes 22 n},{frozen.bytes 22 n},{update.bytes 22 n},{size},{altered},{gained},{lost}"
    (← IO.getStdout).flush
    if before == after then break
    current := winner

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println detail
  for minimum in [3,4] do
    for depth in [1,8,32] do
      let ps := phrases ((greedy 22 minimum 65536 depth).tokens xs)
      comparison name minimum depth xs.length "numeric" ps (direct {} ps)
      comparison name minimum depth xs.length "recent" ps (nearest {} {} ps)

structure Point where
  key : String
  seed : String
  policy : String
  bytes : Nat
  passes : Nat
  fits : Nat

/-- Compare work after the seed is available. A pass computes one
    complete schedule. A fit trains one new triple of prefix books. -/
def dominates (a b : Point) :=
  a.key == b.key && a.bytes ≤ b.bytes && a.passes ≤ b.passes && a.fits ≤ b.fits &&
    (a.bytes < b.bytes || a.passes < b.passes || a.fits < b.fits)

def frontier (file : String) : IO Unit := do
  let lines := (← IO.FS.lines file).toList.drop 1
  let mut pool := #[]
  let mut oldKey := ""
  let mut previous := 0
  let mut oldPass := 0
  for line in lines do
    let fields := line.splitOn ","
    unless fields.length == 17 do throw <| IO.userError "bad prices"
    let v := fields.toArray.map fun f => f.toNat?.getD 0
    let key := String.intercalate "," (fields.take 3)
    let seed := fields[3]!
    let n := v[4]!
    if n == 1 then
      pool := pool.push (Point.mk key seed "initial" v[10]! 0 0)
    else unless oldKey == key++seed && previous == v[6]! && oldPass+1 == n do
      throw <| IO.userError "bad pass linkage"
    unless v[9]! == min v[7]! v[8]! && v[7]! ≤ v[6]! && v[13]! == min v[11]! v[12]!
        && v[11]! ≤ v[10]! do throw <| IO.userError "wrong selection"
    oldKey := key++seed
    previous := v[9]!
    oldPass := n
    pool := pool.push (Point.mk key seed "frozen" v[11]! n (n-1))
    pool := pool.push (Point.mk key seed "retrained" v[12]! n n)
  IO.println "file,minimum,depth,seed,policy,bytes,passes,fits,frontier"
  let mut selected := 0
  for a in pool do
    let active := !(pool.any (fun b => dominates b a))
    if active then selected := selected+1
    IO.println s!"{a.key},{a.seed},{a.policy},{a.bytes},{a.passes},{a.fits},{active}"
  IO.eprintln s!"{selected} nondominated of {pool.size}"

end Pricing

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => Pricing.put dir
  | ["--oracle"] => Pricing.oracle
  | ["--bursts"] => Pricing.bursts
  | ["--frontier",file] => Pricing.frontier file
  | [path] => Pricing.file path
  | _ => throw <| IO.userError "DistanceStudy --vectors DIR | --oracle | --bursts | --frontier CSV | file"
