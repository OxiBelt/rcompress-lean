import RCompress.Formats.Container.PayloadDispatch

open RCompress RCompress.Container RCompress.Container.Stream Wire

def words : Nat → List Bytes
  | 0 => [[]]
  | n+1 =>
    let xs := words n
    [0,1,2,9,10,128,255].flatMap fun b => xs.map (b::·)

def trial (label : String) (samples : List Bytes) : IO Unit := do
  let mut cases := 0
  let mut accepted := 0
  let mut used := 0
  let mut early := 0
  let e : Entry := ⟨3,[0,1,2]⟩
  for xs in samples do
    for q in [Debt.prior [],.prior [e],.due 0 0 [],.mismatch] do
      let chunk := Segment.scanner Route.reader (.initial 5 q) xs.length
      let tail : Bytes := [9,0,19]
      let data := xs++tail
      let got := chunk.read data
      let reference := ((Piece.parse xs).bind (Route.applyTo q 5)).map (·,tail)
      let calls := chunk.calls chunk.start data
      unless got == reference && calls ≤ xs.length do throw <| IO.userError "dispatch"
      if calls < xs.length then early := early+1
      cases := cases+1
      if got.isSome then accepted := accepted+1
      used := used+calls
  IO.println s!"{label},{samples.length},{cases},{accepted},{early},{used}"

def main : IO Unit := do
  IO.println "kind,bodies,cases,success,early,used"
  for n in [:5] do trial s!"all-{n}" (words n)
  let max : Bytes := List.replicate 65536 0
  trial "padding" [max,max.set 1 1,max.set 32768 2,max.set 65535 9]
  let e : Entry := ⟨3,[0,1,2]⟩
  let ds := [[],[e],[e,e],List.replicate 256 e]
  trial "directory" (ds.map fun xs => Piece.put (.directory ⟨5,xs⟩))
  trial "ordinary" [Piece.put (Store.piece [12,9,44]),Piece.put (.footer ⟨65535,0⟩)]
