import RCompress.Formats.Gzip.SubfieldValidation

open RCompress Gzip Gzip.Subfields
namespace GHighStudy

def candidates (n : Nat) : List (List Subfield) :=
  if n == 0 then [[]] else
    (List.range (n-3)).attach.flatMap fun ⟨k,h⟩ =>
      (candidates (n-4-k)).map (⟨17,23,List.replicate k 2⟩::·)
termination_by n
decreasing_by have := List.mem_range.mp h;omega

def test (n : Nat) : IO Unit := do
  let rows := candidates n
  let mut total := 0
  let mut passed := 0
  let mut optimum := 0
  let mut expected := 0
  for xs in rows do
    let bs := bytes xs
    let must := Check.controls 0 xs
    let mut best := n+1
    for mask in [:2^n] do
      let s := (List.range n).filter (mask.testBit ·)
      let ok := Check.oracle s 0 bs
      unless ok == must.all s.contains do throw <| IO.userError "prediction"
      if ok then
        let charged := Check.charges s 0 xs
        unless charged.all s.contains && charged.eraseDups == charged &&
            charged.length == must.length do throw <| IO.userError "charges"
        passed := passed+1
        best := min best s.length
      total := total+1
    unless best == 3*xs.length do throw <| IO.userError "optimal"
    optimum := optimum+best
    expected := expected+2^(n-must.length)
  unless expected == passed do throw <| IO.userError "census"
  IO.println s!"{n},{rows.length},{total},{passed},{optimum}"

end GHighStudy

def main : IO Unit := do
  IO.println "length,layouts,masks,forcing,min_reads"
  for n in [:16] do GHighStudy.test n
