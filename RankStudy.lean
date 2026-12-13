import RCompress.Algorithms.RankChoice

open RCompress CRC CRC.Pivot

namespace RankStudy

/-- Compare the compact index with the residue matrix. Full data storage
    is checked byte for byte as a transposition within each distance. -/
def one (limit : Nat) (both : Bool) (h : Nat) : IO (Nat × Nat) := do
  let p := reach 0 limit both h
  let c := pack p
  let matrix := prepare p
  unless c.bytes == price p && c.extra.size == paidWords matrix &&
      c.directory.size == extent p && c.shared == matrix.shared do
    throw <| IO.userError "size"
  let mut total := 0
  for d in [1:extent p+1] do
    unless address c.directory d == total do throw <| IO.userError "address"
    let mut entries := 0
    for r in [:d] do
      let g := p.row d r
      for j in [:g.count] do
        unless c.atSlot d r j == matrix.cell d r j do throw <| IO.userError "cell"
        entries := entries+1
    unless entries == seats p d do throw <| IO.userError "distance total"
    total := total+entries
  unless total == c.extra.size do throw <| IO.userError "total"
  let mut queries := 0
  for d in [1:limit+2] do
    for n in [:limit+1] do
      unless c.query p d n == matrix.query p d n do
        throw <| IO.userError s!"different {limit} {both} {h} {d} {n}"
      queries := queries+1
  return (total,queries)

def compare : IO Unit := do
  let mut cases := 0
  let mut cells := 0
  let mut queries := 0
  for limit in [0,1,2,3,17,127,255,258] do
    for both in [false,true] do
      for h in [0,1,2,3,4,8,16,31,64,128,258] do
        let (n,m) ← one limit both h
        cases := cases+1
        cells := cells+n
        queries := queries+m
  IO.println s!"{cases} layouts, {cells} paid cells, {queries} table comparisons"

/-- Locate every jump of the exact price function by linear enumeration,
    then compare the search at either side of each jump. -/
def selection : IO Unit := do
  let mut total := 0
  for limit in [0,1,2,3,17,127,255,258] do
    for both in [false,true] do
      let prices := (List.range (limit+1)).map fun h => price (reach 0 limit both h)
      for z in prices.eraseDups do
        for budget in [z-1,z,z+1] do
          let wanted := prices.findIdx? (fun x => x ≤ budget)
          let got := select limit both budget
          unless got.map Prod.fst == wanted && (got.all fun x => x.2 ≤ 9) do
            throw <| IO.userError "search"
          total := total+1
  IO.println s!"{total} threshold checks"

def frontier : IO Unit := do
  IO.println "bidirectional,extra_xors,base_bytes,checkpoint_bytes,directory_bytes,total_bytes,residue_counts,distance_counts,decision_tests"
  for both in [false,true] do
    let mut prev := 2^32
    for h in [:259] do
      let p := reach 0 258 both h
      let bytes := price p
      if bytes < prev then
        let some (best,w) := select 258 both bytes | throw <| IO.userError "rejected"
        let (byWords,_) := choose 258 both (quick p)
        unless best == h && byWords ≤ h do throw <| IO.userError "wrong threshold"
        let d := extent p
        IO.println s!"{both},{h},1036,{4*quick p},{2*d},{bytes},{d*(d+1)/2},{d},{w}"
      else if bytes > prev then throw <| IO.userError "increased"
      prev := bytes

end RankStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--compare"] => RankStudy.compare
  | ["--selection"] => RankStudy.selection
  | ["--frontier"] => RankStudy.frontier
  | _ => throw <| IO.userError "RankStudy --compare | --selection | --frontier"
