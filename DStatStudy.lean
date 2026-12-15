import RCompress.Formats.Deflate.PriceQueries

open RCompress Deflate Deflate.Describe

namespace DStatStudy

def code (x : Pulse.Bank) := [x.fixed,x.a,x.b,x.c,x.d,x.e,x.full]

def test (cap : Nat) : IO Unit := do
  let mut raw := 0
  let mut checks := 0
  let mut columns : Std.HashMap (List (Option Nat)) (List Nat) := {}
  let mut counts : Std.HashSet (List Nat) := {}
  for a in [1:cap+1] do
    for b in [a:cap+1-a] do
      raw := raw+1
      let pair : List Batch := [⟨8,a-1⟩,⟨8,b-1⟩]
      let key := Pulse.collect pair
      let seven := Pulse.probes.map fun (d,r) => key.read d r
      if let some old := columns[seven]? then
        unless old == code key do throw <| IO.userError "tie"
      columns := columns.insert seven (code key)
      counts := counts.insert (code key)
      for d in [:8] do
        for r in [:8] do
          let p := Joint.model r 8 d
          let sum := Joint.plus (Number.rate p 8 false a) (Number.rate p 8 false b)
          unless key.read d r == sum do throw <| IO.userError "coordinates"
          checks := checks+1
  unless columns.size == counts.size do throw <| IO.userError "cardinality"
  IO.println s!"{cap},{raw},{checks},{counts.size},{raw-counts.size}"

end DStatStudy

def main : IO Unit := do
  IO.println "sum_cap,pairs,prices,signatures,saved"
  for cap in [8,16,32,64,128,256,318] do DStatStudy.test cap
