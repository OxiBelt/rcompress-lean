import RCompress.Formats.Container.PeakComposition

open RCompress RCompress.Container Placement Joint Stream Stream.Pressure Experiments.Box

namespace MPairStudy

def cases (n : Nat) (mode : Nat) : List Piece :=
  (List.range n).flatMap fun i =>
    let data := Store.piece (List.replicate (if mode == 0 then i%4 else i*113%131) (UInt8.ofNat i))
    if mode == 2 then [metadata .metadata [custom [UInt8.ofNat i]],data] else
      if mode == 3 then [data,.padding ((n-i)*193%167)] else [data]

def run (s : Brotli.Standard) (ps : List Piece) (mode : Nat) : IO Unit := do
  let mut ready := 0
  let mut cuts := 0
  let mut equal := 0
  let mut wins := 0
  for i in [:ps.length+1] do
    let u := Batch.gap ps i
    let some raw := u.emit {} | continue
    let some d := u.pick | throw <| IO.userError "directory"
    let some f := Frame.parse raw | throw <| IO.userError "parse"
    let some _ := extract {} s 20000 raw | throw <| IO.userError "execution"
    ready := ready+1
    cuts := cuts+raw.length+1
    for r in [Reader.pocket,Reader.fixed,Reader.stream] do
      let a := u.left.foldl (Joint.push r) Joint.empty
      let b := u.right.foldr (Joint.pop r) Joint.empty
      let predicted := Joint.price a b (r.pay (u.slot d).chunk) (r.pay (u.lastRow d).chunk)
      unless predicted == frameBill r {} f && predicted == observed r {} s 20000 full raw do
        throw <| IO.userError "envelope"
    if frameBill .stream {} f == max (Trade.mass u.left) (Trade.mass u.right) then equal := equal+1
    if frameBill .stream {} f < frameBill .fixed {} f then wins := wins+1
  IO.println s!"{mode},{ps.length},{ps.length+1},{ready},{cuts},{equal},{wins}"

end MPairStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "pattern,chunks,gaps,placed,byte_cuts,queue_exact,streaming_reduces"
  for mode in [:4] do
    for n in [1,2,5,12,22] do MPairStudy.run std (MPairStudy.cases n mode) mode
