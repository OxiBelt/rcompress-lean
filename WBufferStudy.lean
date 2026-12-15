import RCompress.Algorithms.Waves.BoundedIssue

open RCompress LZ LZ.Wave Rebase

namespace WBufferStudy

def emit (s : Bytes) (x : UInt8) := x :: s

def test (r d : Nat) : IO Unit := do
  let menu := Profile.menu r
  let f : Fee := fun m => 3+m.stages
  let h := (List.range 48).map UInt8.ofNat
  let ts : List Token := [.copy d 25,.lit 71,.copy 1 15,.copy 5 21]
  let some out := decode ⟨128,3,258⟩ h ts | throw <| IO.userError "source"
  let mut peak := 0
  let mut kept := 0
  let mut total := 0
  let mut visits := 0
  for cap in [max d 5,32,48,56] do
    let xs := Shortcut.program cap ts
    let some path := Local.plan menu f xs | throw <| IO.userError "path"
    let mut q := some (Buffer.start cap h path.tasks ([] : Bytes))
    for op in xs do
      q := Buffer.push emit menu cap q op
      let some s := q | throw <| IO.userError "issue"
      unless s.history.length ≤ cap && s.buffer.length == s.count && s.count < 2^r do
        throw <| IO.userError "bounds"
      peak := max peak s.count
      kept := max kept s.history.length
      visits := visits+1
    let some done := q | throw <| IO.userError "replay"
    unless done.sink.reverse == out && done.todo.isEmpty && done.count == 0 &&
        done.history == retain cap (h++out) do throw <| IO.userError "output"
    total := total+path.tasks.length
    let first := xs.headD (.byte 0)
    for task in [Wave.Task.mk ⟨2^r,0⟩ 0,⟨⟨2^r,0⟩,2^r+1⟩,⟨⟨2^r,r+1⟩,1⟩] do
      unless (Buffer.advance emit menu cap (Buffer.start cap h [task] []) first).isNone do
        throw <| IO.userError "task validation"
  IO.println s!"{2^r},{d},{total},{visits},{kept},{peak}"

end WBufferStudy

def main : IO Unit := do
  IO.println "width,distance,issues,prefixes,history_peak,buffer_peak"
  for r in [:6] do
    for d in [1,2,3,5,8,13,19,31] do WBufferStudy.test r d
