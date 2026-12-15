import RCompress.Formats.Container.PeakReplay

open RCompress RCompress.Container RCompress.Container.Stream
open Pressure Experiments.Box

namespace KChainStudy

def input (n mode : Nat) : List Piece :=
  (List.range n).flatMap fun i =>
    let data := Store.piece (List.replicate (if mode == 1 then (i*111+13)%178 else i%5) (UInt8.ofNat i))
    match mode with
    | 2 => [.padding (if i%2 == 1 then 0 else (31*i)%208),data]
    | 3 => [metadata .metadata [custom [UInt8.ofNat i]],data]
    | _ => [data]

def check (std : Brotli.Standard) (p : Policy) (xs : Bytes) : IO (Nat × Nat × Nat) := do
  let parts := [xs.take 5,(xs.drop 5).take 129,[],xs.drop 134]
  let some answer := Extraction.decode p std 65535 65535 parts | throw <| IO.userError "archive"
  let some f := Frame.parse xs | throw <| IO.userError "frame"
  unless Packed.decode false p std 65535 65535 parts == some answer &&
      Packed.decode true p std 65535 65535 parts == some answer do
    throw <| IO.userError "result"
  for r in [Reader.pocket,.fixed,.stream] do
    unless observed r p std 65535 65535 xs == frameBill r p.profile f do
      throw <| IO.userError "measurement"
  let x := frameBill .pocket p.profile f
  let y := frameBill .fixed p.profile f
  let z := frameBill .stream p.profile f
  unless z ≤ y && y ≤ x && x ≤ y+9 do throw <| IO.userError "order"
  return (x,y,z)

def sweep (std : Brotli.Standard) (conv : Convention) (n mode : Nat) : IO Unit := do
  let p : Policy := {profile := ⟨conv,false⟩}
  let ps := input n mode
  let mut accepted := 0
  let mut payload := 0
  let mut reduced := 0
  let mut fixed := 0
  let mut maxBody := 0
  let mut maxWidth := 0
  for i in [:ps.length+1] do
    let some wire := (Placement.Batch.gap ps i).emit p.profile | continue
    let (x,y,z) ← check std p wire
    accepted := accepted+1
    payload := payload+wire.length
    if z < y then reduced := reduced+1
    if y < x then fixed := fixed+1
    maxBody := max maxBody (y-z)
    maxWidth := max maxWidth (x-y)
  unless accepted > 0 do throw <| IO.userError "no place"
  IO.println s!"{conv == .ordering},{mode},{n},{ps.length+1},{accepted},{payload},{fixed},{reduced},{maxWidth},{maxBody}"

end KChainStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,mode,rows,gaps,accepted,bytes,width_wins,body_wins,max_width_gain,max_body_gain"
  for c in [Convention.main,.ordering] do
    for mode in [:4] do
      for n in [1,4,10,24] do KChainStudy.sweep s c n mode
