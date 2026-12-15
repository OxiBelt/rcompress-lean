import RCompress.Experiments.SlotExamples
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Dual PrefixCode.PM

namespace DDualStudy

def check (cap n : Nat) : IO Unit := do
  let mut profiles := 0
  let mut exact := 0
  let mut gap := 0
  let mut peak := 0
  let mut above := 0
  let mut bad := 0
  let mut tied := 0
  let words := admissible n cap
  for xs in vectors 3 n do
    let indices := List.range n
    let amount := (2^cap : Nat)
    let some feasible := words.minOn? (pathCost xs) | throw <| IO.userError "oracle"
    let best := amount * pathCost xs feasible
    let mut strongest := 0
    let mut full := false
    for p in [:3*amount+1] do
      let f := fun i => amount * width xs i
      let target := fun i => ((List.range' 1 cap).minOn? (tax cap p (f i))).getD 0
      unless indices.all (fun i => decide (Stable cap p (f i) (target i))) do
        throw <| IO.userError "local"
      let m := mass cap target indices
      let val := weight f target indices + p*m - p*amount
      unless val ≤ best do throw <| IO.userError "bound"
      if m > amount then above := above+1
      if val == best && m != amount then tied := tied+1
      if m == amount then full := true
      strongest := max strongest val
    if full then bad := bad+1
    profiles := profiles+1
    if strongest == best then exact := exact+1
    gap := gap + (best-strongest)
    peak := max peak (best-strongest)
  IO.println s!"{cap},{n},{profiles},{words.length},{above},{tied},{bad},{exact},{gap},{peak}"

end DDualStudy

def main : IO Unit := do
  IO.println "depth,leaves,histograms,books,overfull,tight_unbalanced,full_anchor,exact,gap_units,peak_units"
  for cap in [1:5] do
    for n in [2:7] do
      if n ≤ 2^cap then DDualStudy.check cap n
