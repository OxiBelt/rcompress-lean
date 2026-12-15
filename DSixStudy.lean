import RCompress.Formats.Deflate.ReducedTariff

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse

def main : IO Unit := do
  IO.println "runs,examples,keys,seven,six"
  for count in [:5] do
    let mut complete : Std.HashSet (List Nat) := {}
    let mut signature : Std.HashSet (List (Option Nat)) := {}
    let mut packed : Std.HashSet (List (Option Nat)) := {}
    let mut examples := 0
    let mut todo : List (List Batch) := [[]]
    for _ in [:count] do
      todo := todo.flatMap fun xs =>
        (List.range 15).map fun n => Batch.mk 8 n::xs
    for runs in todo do
      let a := collect runs
      complete := complete.insert [a.fixed,a.a,a.b,a.c,a.d,a.e,a.full]
      signature := signature.insert (probes.map (fun (d,r) => a.read d r))
      packed := packed.insert (six.map (fun (d,r) => a.read d r))
      examples := examples+1
    unless complete.size == signature.size && signature.size == packed.size do
      throw <| IO.userError "coverage"
    IO.println s!"{count},{examples},{complete.size},{signature.size},{packed.size}"
