import RCompress.Cost.LayerSupport

open RCompress Marginal Deflate.Splice.EditBudget

namespace LayerStudy

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).flatMap (fun xs => spectrum.map (·::xs))

deriving instance Hashable for Layers

def oracle : IO Unit := do
  let mut merges := 0
  let mut queries := 0
  for cap in [:6] do
    let mut keys : Std.HashMap (List Nat) Layers := {}
    for n in [:6] do
      for xs in words n do
        let a := Marginal.pack cap xs
        let scores := (List.range (cap+1)).map (fun k => optimum xs k)
        unless scores == (List.range (cap+1)).map a.query && keys.getD scores a == a &&
            layers cap a.values == a do throw <| IO.userError "summary"
        keys := keys.insert scores a
        queries := queries+cap+1
        for i in [:n+1] do
          let b := Marginal.pack cap (xs.take i)
          let c := Marginal.pack cap (xs.drop i)
          unless Layers.merge cap b c == a && Layers.merge cap c b == a do
            throw <| IO.userError "split"
          merges := merges+1
    IO.println s!"{cap},{keys.size},{queries},{merges}"

def first (n : Nat) (order : List Nat) :=
  (List.range (order.length+1)).find? fun j => (Marginal.pack n (order.take j)).g9 == n

def scenario (name : String) (gains : List Nat) : IO Unit := do
  for k in [1,2,4,8,16,32] do
    let summary := Marginal.pack k gains
    let value := summary.query k
    let stop := ((first k gains).map toString).getD "NA"
    unless value == optimum gains k do throw <| IO.userError "query"
    IO.println s!"{name},{gains.length},{k},{value},{stop},{summary.g1},{summary.g2},{summary.g4},{summary.g7},{summary.g8},{summary.g9}"

def examples : IO Unit := do
  IO.println "workload,boundaries,budget,savings,ready,at1,at2,at4,at7,at8,at9"
  let xs := (List.range 8).flatMap fun p =>
    (Deflate.Splice.Pad.patterns p).map (fun h => gain p 3 h)
  scenario "padding" xs
  scenario "reverse" xs.reverse
  scenario "all_nines" (List.replicate 128 9)
  scenario "late" (List.replicate 128 8 ++ List.replicate 16 9)

end LayerStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then
    IO.println "cap,answers,cumulative_queries,cumulative_splits"
    LayerStudy.oracle
  else LayerStudy.examples
