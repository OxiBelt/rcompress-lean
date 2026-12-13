import RCompress.Cost.TicketWork
import RCompress.Cost.TicketDepth
import RCompress.Experiments.TicketWire
import RCompress.Cost.OnlineProof

open RCompress Wire Brotli Brotli.Encode

namespace TicketStudy
open Encode.Optimal Optimal.Burst Columns

def permutations (xs : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => xs.flatMap fun i => (permutations (xs.erase i) n).map (i::·)

structure Trial where
  values : List Nat
  picks : List Nat

def trials := (permutations [2,3,4,5,6] 5).map fun ns =>
  Trial.mk ns (Exhibit.results (Exhibit.bids ns))

def pairs := (List.range 5).flatMap fun i => (List.range i).map (·,i)

def ask (q : Nat × Nat) (x : Trial) := decide (x.values[q.1]! < x.values[q.2]!)

def classes (xs : List Trial) := (xs.map Trial.picks).eraseDups.length

/-- Try every discriminating comparison on the remaining price
    assignments. A binary tree of height n cannot cover over 2^n classes. -/
def feasible : Nat → List Trial → Bool
  | 0, xs => classes xs ≤ 1
  | n+1, xs => Id.run do
    let count := classes xs
    if count ≤ 1 then return true
    if 2^(n+1) < count then return false
    for q in pairs do
      let (a,b) := xs.partition (ask q)
      if a.isEmpty || b.isEmpty then continue
      if feasible n a && feasible n b then return true
    return false

def explore : IO Unit := do
  if feasible 5 trials || !feasible 6 trials then throw <| IO.userError "depth"
  IO.println "left,right,lowerClasses,upperClasses,withinSix"
  let names := #[1,10,2,3,17]
  for q in pairs do
    let (a,b) := trials.partition (ask q)
    let ok := feasible 5 a && feasible 5 b
    IO.println s!"{names[q.1]!},{names[q.2]!},{classes a},{classes b},{ok}"

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let some std := standard | throw <| IO.userError "dictionary"
  for (x,j) in Exhibit.rows.zipIdx do
    let books := Exhibit.library x
    let some trees := parseBooks {} books | throw <| IO.userError "headers"
    let charged := freeze {} trees
    unless Exhibit.results charged == Exhibit.results (Exhibit.bids x) do
      throw <| IO.userError "realized prices"
    for i in List.finRange 8 do
      let packets := Exhibit.plan x i
      let wire := Packed.write 16 {} 22 books packets
      let original := Late.repeated 22
      unless decompress std 22 wire == some original &&
          decompress std 21 wire == none do throw <| IO.userError "ticket round trip"
      IO.FS.writeBinFile (dir / s!"{j}-{i.val}.br") ⟨wire.toArray⟩
      IO.FS.writeBinFile (dir / s!"{j}-{i.val}.bin") ⟨original.toArray⟩
  IO.println "44 complete price assignments at eight legal histories"

def prices (m : Nat) : Rates :=
  ⟨fun _ => some 1,fun i =>
    if m == 0 then none else if m == 1 then some 0 else if m == 2 then some 1 else
    if (5*i+3)%m == 0 then none else some ((7*i+3*m)%12)⟩

/-- Search every numeric symbol using only the forward affine resolver. -/
def numbers (p : Distances) (d : Nat) : List Index := Id.run do
  let mut out := []
  for k in [16:p.alphabet] do
    let delta := (d-p.resolve {} k 0)/p.scale
    if delta < 2^p.bits k && p.resolve {} k delta == d then
      out := Index.mk k delta :: out
  return out.reverse

def exact (m : Config) (p : Rates) (r : Recent) (num : List Index) : Option Ticket :=
  let ordered := [1,10,11,12,13,14,15,2,3,4,5,6,7,8,9]
  let short := (ordered.filter (r.short · == r.last)).map (Index.mk · 0)
  let price (j : Index) : Option Ticket :=
    (p.distances j.code).map fun a => ⟨j,a+m.params.bits j.code⟩
  ((short++num).filterMap price).minOn? Ticket.cost

def oracle : IO Unit := do
  let ranks := permutations [2,3,4,5,6] 5
  let mut seen := []
  for x in ranks do
    let p := Exhibit.bids x
    let got := Exhibit.results p
    unless Exhibit.six.apply p == got do throw <| IO.userError "comparison tree"
    if !seen.contains got then seen := got::seen
  unless seen.length == 44 && Exhibit.examples.all seen.contains do throw <| IO.userError "outcomes"
  let mut count := 0
  let mut missing := 0
  for post in List.finRange 4 do
    for direct in List.finRange 16 do
      let mode := Config.mk post direct
      for d in [1,4,20,700,65536,16777200] do
        let num := numbers mode.params d
        unless num.length == 1 do throw <| IO.userError "numeric"
        for delta in [:9] do
          for c in [d,d+1] do
            for e in [d,d+2] do
              let r := Recent.mk d (max 1 (d+delta-4)) c e
              for k in [:8] do
                let p := prices k
                let table := shared mode p r
                for i in List.finRange 8 do
                  let trial := exact mode p (Cache.view r i) num
                  unless table i == trial do throw <| IO.userError "shared ticket"
                  if trial.isNone then missing := missing+1
                  count := count+1
  IO.println s!"{ranks.length} rankings, {seen.length} answers, {count} prices, {missing} unavailable"

end TicketStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => TicketStudy.vectors dir
  | ["--search"] => TicketStudy.explore
  | ["--oracle"] => TicketStudy.oracle
  | _ => throw <| IO.userError "TicketStudy --oracle | --search | --vectors DIR"
