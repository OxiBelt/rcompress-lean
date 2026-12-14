import RCompress.Cost.StairLimits

open RCompress Marginal
namespace StairStudy

/-- Lexicographic enumeration of the independently specified order
    constraints. No binomial coefficient or search is used. -/
def generate (cap : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (List.range (cap+1)).flatMap fun i =>
      (generate i d).map (i::·)

def oracle : IO Unit := do
  let mut total := 0
  let mut queries := 0
  for cap in [:16] do
    let mut i := 0
    for xs in generate cap 6 do
      let s := fromRow xs
      unless s.number == i && recover cap i == s && layers cap s.values == s do
        throw <| IO.userError s!"inverse {cap} {i}"
      let h := train s.values
      for k in [:cap+1] do
        unless h.query k == s.query k do throw <| IO.userError "curve"
        queries := queries+1
      total := total+1
      i := i+1
    unless i == capacity cap do throw <| IO.userError "coverage"
  IO.println s!"{total} ordered tuples, {queries} queries"

def report (cap : Nat) : IO Unit := do
  let n := capacity cap
  let width := bits cap
  let maxTests := 6*(max 1 (2*cap)).log2
  let mut high := 0
  for i in [:257] do
    let code := i*(n-1)/256
    let s := recover cap code
    let probes := Stair.load cap 6 code
    unless s.number == code && probes ≤ maxTests do throw <| IO.userError "large"
    high := max high probes
  let raw := if cap == 0 then 0 else 6*(cap.log2+1)
  let initial := (cap+6)*Stair.volume cap 5
  IO.println s!"{cap},{n},{width},{raw},{raw-width},{high},{maxTests},{initial}"

end StairStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then StairStudy.oracle else
    IO.println "budget,states,rank_bits,six_fields,saved,observed_probes,maximum_probes,naive_product"
    for n in [0,1,2,3,4,5,8,15,16,32,44,64,117,118,300,762,1024,4862,4863,196197,7910339] do
      StairStudy.report n
