import RCompress.StudyBase
open RCompress Zstd
open RCompress.Zstd.Quotient

abbrev Labels := Array (Array (Nat × List Nat))

def get (d : Labels) (i j : Nat) := ((d[i]?.getD #[])[j]?).getD (0,[])

def optimize (t : Book) (d : Labels) (i j : Nat) : Nat × List Nat := Id.run do
  let mut answer := get d i j
  for s in [:((t[i]?.getD #[]).size)] do
    let a := atCell t i s
    let b := atCell t j s
    let tail := get d a.1 b.1
    let next := a.2 + tail.1 - b.2
    if answer.1 < next then answer := (next,s :: tail.2)
  return answer

def round (t : Book) (d : Labels) :=
  Array.ofFn fun i : Fin t.size => Array.ofFn fun j : Fin t.size =>
    optimize t d i.val j.val

def test (name : String) (t : Book) : IO Unit := do
  let mut d : Labels := #[]
  for n in [:14] do
    let next := round t d
    IO.println s!"{name} horizon {n+1} {(next.map (fun row => row.map Prod.fst))}"
    if next == d then break
    d := next
  for i in [:t.size] do
    for j in [:t.size] do
      let (charge,query) := get d i j
      unless charge == FSE.penalty i j && query.length ≤ 2 do
        throw <| IO.userError "not the predicted pairwise difference"
  IO.println s!"{name} upper row with witnesses {d[t.size-1]?}"

def label (qs : List Sequence) : Label :=
  let s := tally qs
  ⟨s.state,s.bits⟩

def twoMatches (l m : Nat) : List (List Sequence) :=
  (List.range' 2 (l-1)).flatMap fun d =>
    (List.range' 3 (m-5)).map fun n => [⟨d,5,n⟩,⟨l-d,5,m-n⟩]

def main : IO Unit := do
  test "LL" Zstd.Quotient.ll
  test "ML" Zstd.Quotient.ml
  let mut trials := 0
  for tot in [8:80] do
    for l in [2:tot-5] do
      let m := tot-l
      let options := twoMatches l m
      let row := Frontier.prune Prod.fst (options.map fun qs => (label qs,qs))
      trials := trials + options.length
      if row.length != 1 then throw <| IO.userError s!"nonseparable choices {l} {m}"
  IO.println s!"all Cartesian menus collapsed to one label over {trials} options"
  for tot in [8:90] do
    for l in [2:tot-5] do
      let m := tot-l
      let a := twoMatches l m
      for cut in [5:tot-2] do
        let options := a.filter fun qs =>
          match qs with
          | q :: _ => q.literals + q.length == cut
          | [] => false
        let row := Frontier.prune Prod.fst (options.map fun qs => (label qs,qs))
        if row.length == 3 then
          IO.println s!"cut three {l} {m} {cut} {options.length} {repr row}"
          return
  throw <| IO.userError "missing regression witness"
