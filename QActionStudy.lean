import RCompress.Formats.Container.ArchiveDispatch

open RCompress Wire RCompress.Container RCompress.Container.Stream

def observe (z : Route.Position) :=
  (z.1,z.2.1,z.2.2.2,z.2.2.1.finished,z.2.2.1.exported)

def trial (c : Convention) (s : Brotli.Standard) (n : Nat) : IO Unit := do
  let p : Policy := {profile := {convention := c}}
  let values := (List.range n).map fun i => List.replicate (i%5) (UInt8.ofNat i)
  let entries := values.map Store.piece
  let credit := values.flatten.length
  let mut tests := 0
  let mut success := 0
  let mut completed := 0
  for i in [:n+1] do
    let split : Placement.Split := ⟨entries.take i,entries.drop i⟩
    let some fullFrame := split.emit p.profile | throw <| IO.userError "writer"
    let raw := fullFrame.drop 5
    for data in [raw,raw.dropLast,raw++[0],raw++[128],raw.modify (raw.length/2) (· ^^^ 1)] do
      for cap in [0,8,64,Stream.full] do
        for k in [credit,credit+1,credit-1] do
          let st : Route.MachineState := (LayoutState.start p.profile (c.encode true),{},k)
          let driver := Extraction.driver p s k
          let ref := send cap driver.push 5 st data
          let got := Recurrence.run (Route.scan p s k cap) (5,st) data
          let close := fun a : Route.Position => driver.close a.1 a.2
          unless got.map observe == ref.map observe &&
              (got.bind close) == (ref.bind close) do throw <| IO.userError "composition"
          tests := tests+1
          if got.isSome then success := success+1
          if (got.bind close).isSome then completed := completed+1
  IO.println s!"{c == .ordering},{n},{n+1},{credit},{tests},{success},{completed}"

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,resources,gaps,credit,streams,ends,accept"
  for c in [Convention.main,.ordering] do
    for n in [1,2,3,8,16] do trial c std n
