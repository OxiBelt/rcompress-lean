import RCompress.Algorithms.Waves.IssuePrefix

open RCompress LZ LZ.Wave Rebase

namespace WPartialStudy

def push (s : Bytes) (b : UInt8) := b::s

def test (id : Nat) (ts : List Token) (r : Nat) : IO Unit := do
  let menu := Profile.menu r
  let h := (List.range 32).map UInt8.ofNat
  let some out := decode ⟨128,1,258⟩ h ts | throw <| IO.userError "source"
  let rows := (Folded.histories Profile.total ts menu 64).output
  let mut checked := 0
  let mut pending := 0
  let mut peak := 0
  let mut commits := 0
  for x in rows do
    let cap := x.price.1
    let ops := Shortcut.program cap ts
    let mut s := some (Buffer.start cap h x.tasks ([] : Bytes))
    let mut i := 0
    for op in ops do
      i := i+1
      s := Buffer.push push menu cap s op
      let some z := s | throw <| IO.userError "advance"
      let lag := Buffer.waiting x.tasks i
      let expected := out.take (i-lag)
      unless z.count == lag && z.sink.reverse == expected &&
          z.history == retain cap (h++expected) do throw <| IO.userError "prefix"
      checked := checked+1
      if z.count > 0 then pending := pending+1 else commits := commits+1
      peak := max peak lag
  IO.println s!"{id},{2^r},{rows.length},{checked},{pending},{commits},{peak}"

end WPartialStudy

def main : IO Unit := do
  IO.println "case,width,plans,prefixes,partial,commits,max_lag"
  let data : List (List Token) := [[],[.lit 7],[.copy 1 32],[.copy 3 24,.copy 7 15],
    [.copy 4 22,.lit 19,.copy 3 25,.copy 1 31]]
  for (ts,id) in data.zipIdx do
    for r in [:6] do WPartialStudy.test id ts r
