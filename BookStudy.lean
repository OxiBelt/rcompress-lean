import RCompress.StudyBase

open RCompress PrefixCode PrefixCode.PM

def histograms (values : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tails := histograms values n
    (List.range values).flatMap fun x => tails.map (x::·)

def compareSmall : IO Unit := do
  let mut cases := 0
  let mut checked := 0
  let mut incomplete := 0
  let mut differences := 0
  for n in [2:7] do
    let inputs := histograms (if n < 6 then 4 else 3) n
    for b in [1:5] do
      let available := admissible n b
      if n > 2^b then
        unless available.isEmpty do throw <| IO.userError "capacity"
        continue
      for xs in inputs do
        let a := fast xs b
        let cost := pathCost xs a
        let sum := a.sum
        unless a == train xs b && compact xs b == a && a.length == n && used a b == 2^b &&
            a.all (fun v => 0 < v && v ≤ b) do
          throw <| IO.userError "reconstruction"
        let raw := encode (xs.mergeSort) b
        if area b raw < 2^b then incomplete := incomplete+1
        if raw.sum != a.sum then differences := differences+1
        unless available.all (fun p =>
            let rival := pathCost xs p
            cost < rival || (cost == rival && sum ≤ p.sum)) do
          throw <| IO.userError s!"oracle mismatch {xs} cap {b} produced {a}"
        cases := cases+1
        checked := checked+available.length
  IO.println s!"checked {cases} histograms and {checked} feasible comparisons"
  IO.println s!"found {incomplete} undersubscribed cost minima and {differences} changed length sums"

def booked (name : String) (b : Nat) (xs : List Nat) : IO Unit := do
  let n := xs.length
  let s := adjusted b (permute xs (order xs))
  let base := trace s s (b-1)
  let tags := trace s s (b-2)
  let a := fast xs b
  let chosen := shortened s b
  let mut visits := 0
  let mut k := 2*(n-2)
  for mask in tags.reverse do
    visits := visits + reads mask k
    k := 2 * rank mask k
  let fullBytes := (base.map List.length).sum
  let bytes := (tags.map List.length).sum
  let steps := scans 0 n chosen
  let actual := pathCost xs a
  unless train xs b == a && compact xs b == a && used a b == 2^b && steps == n+b &&
      visits ≤ bytes && bytes ≤ (b-2)*((2*n+6)/8) do
    throw <| IO.userError "book qualification"
  IO.println s!"{name},{n},{b},{xs.sum},{actual},{a.sum},{a.max?.getD 0},{fullBytes},{bytes},{visits},{n*b},{steps}"

def main (args : List String) : IO Unit := do
  if args != ["--sizes"] then compareSmall
  if args == ["--oracle"] then return
  IO.println "input,n,depth,mass,cost,width_sum,deepest,full_masks,omitted_masks,rank_reads,matrix,scan"
  for (n,b) in [(19,7),(30,15),(40,8),(256,11),(256,15),(286,15),(704,15)] do
    let range := List.range n
    booked "uniform" b (List.replicate n 1)
    booked "one-spike" b (range.map fun i => if i == 0 then 65536 else 1)
    booked "sparse" b (range.map fun i => if i%17 == 0 then i+1 else 0)
    booked "decay" b (range.map fun i => 65536 / ((i+1)*(i+1)))
    booked "irregular" b (range.map fun i => (i*197+i*i*13+97)%3079)
