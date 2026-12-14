import RCompress.Core.PeakFront
import RCompress.Cost.BudgetWork

open RCompress SeriesCost
namespace EventStudy

def choices : List (List Bill) :=
  [[],[⟨0,0⟩],[⟨9,12⟩],[⟨10,3⟩,⟨10,3⟩],[⟨4,5⟩,⟨7,5⟩],
   [⟨5,1⟩,⟨7,3⟩],[⟨3,10⟩,⟨10,3⟩],[⟨7,1⟩,⟨6,3⟩],[⟨7,1⟩,⟨6,4⟩]]

def same (a b : List Bill) :=
  a.length == b.length && a.all (fun x => b.contains x)

def all : List (List Bill) → List Bill
  | [] => [⟨0,0⟩]
  | row :: rows =>
    let rest := all rows
    row.flatMap fun x => rest.map fun y => ⟨x.bytes+y.bytes,max x.peak y.peak⟩

def exhaustive (rows : List (List Bill)) :=
  let xs := all rows
  xs.eraseDups.filter fun x =>
    !(xs.any fun y => x != y && y.peak ≤ x.peak && y.bytes ≤ x.bytes)

def grid : IO Unit := do
  let mut instances := [[]]
  let mut tests := 0
  let mut plans := 0
  let mut bills := 0
  for i in [:6] do
    for rows in instances do
      let answer := Events.frontier id rows
      unless same answer (exhaustive rows) && same answer (SeriesCost.points id rows) &&
          answer.length ≤ i+1 do throw <| IO.userError "price"
      tests := tests+1
      plans := plans+(rows.map List.length).foldl (· * ·) 1
      bills := bills+answer.length
    if i < 5 then instances := choices.flatMap fun row => instances.map (row :: ·)
  IO.println s!"{tests} instances, {plans} schedules, {bills} points"

def costs (n : Nat) (mode : String) : IO Unit := do
  let xs := (List.range n).map fun i =>
    let w := match mode with
      | "increasing" => i+2
      | "permuted" => (i*1337)%n + 2
      | "tied" => i%8 + 2
      | _ => 1
    [Bill.mk 6 1, Bill.mk 5 w]
  let some s := Events.build id xs | throw <| IO.userError "summary"
  let relevant := s.events.filter (Events.natural s.low)
  let h := Events.height s.events.length
  let (sorted,count) := Events.priced h relevant
  let points := Events.sweep s
  unless sorted == Events.arrange s && count ≤ n*h &&
      points.length == (if mode == "dominated" then 1 else if mode == "tied" then min n 8 + 1 else n+1)
    do throw <| IO.userError "cost"
  IO.println s!"{mode},{n},{s.events.length},{relevant.length},{h},{count},{n*h},{points.length},{2*n*(2*n+1)}"

end EventStudy

def main : IO Unit := do
  EventStudy.grid
  IO.println "family,rows,events,live,depth,comparisons,bound,points,baseline"
  for i in [1,4,16,64,256,1024,4096] do
    for mode in ["increasing","permuted","tied","dominated"] do
      EventStudy.costs i mode
