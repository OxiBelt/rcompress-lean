import RCompress.Formats.Deflate.DSideModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse

def main : IO Unit := do
  IO.println "length,interior,signatures,seven_prices,plus_edges"
  for n in [:316] do
    let mut keys : Std.HashSet (List Nat) := {}
    let mut answers : Std.HashSet (List (Option Nat)) := {}
    for i in [:n+1] do
      let a := Flank.shape i (n-i)
      keys := keys.insert [a.fixed,a.a,a.b,a.c,a.d,a.e,a.full]
      let prices := probes.map fun (d,r) =>
        let p := Joint.model r 9 d
        Joint.plus (Number.rate p 9 false (i+1)) (Number.rate p 9 false (n-i+1))
      unless prices == probes.map (fun (d,r) => a.read d r) do throw <| IO.userError "price"
      answers := answers.insert prices
    unless Flank.price n == keys.size && keys.size == answers.size && keys.size ≤ 6 do
      throw <| IO.userError "classification"
    IO.println s!"{n+3},{n+1},{keys.size},{answers.size},{2+keys.size}"
