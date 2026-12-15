import RCompress.Formats.Container.SparsePeak

open RCompress RCompress.Container RCompress.Container.Stream Pressure

namespace KSparseStudy

def run (p : Policy) (s : Brotli.Standard) (n : Nat) (mode : Nat) : IO Unit := do
  let c := p.profile.convention
  let pad := Wire.Varint.Stream.Terminal.expand 9 n ++ List.replicate n 0
  let data := Fill.head
  let endAt := Chunk.put (.footer ⟨0,0⟩)
  let extended := mode ≥ 2
  let payload := match mode with
    | 0 => data++pad
    | 1 => pad++data
    | 2 => data++pad++endAt
    | 3 => data++endAt++pad
    | _ => pad++data++endAt
  let xs := Frame.signature ++ c.encode extended :: payload
  let some _ := Extraction.decode p s 0 n [xs] | throw <| IO.userError "threshold"
  let some f := Frame.parse xs | throw <| IO.userError "wire"
  let a := old p s 0 n xs
  let b := charged false p s 0 n xs
  let z := cost p s 0 n xs
  unless a == frameBill .pocket p.profile f && b == frameBill .fixed p.profile f &&
      z == frameBill .stream p.profile f && a ≤ z+(n-3)+9 && b ≤ z+(n-3) do
    throw <| IO.userError "order"
  if mode == 0 then
    unless xs == Small.wire c n && a == n+8 && b == n-1 && z == 2 do
      throw <| IO.userError "sharpness"
  IO.println s!"{c == .ordering},{n},{mode},{a},{b},{z},{a-z},{b-z}"

end KSparseStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,cap,layout,original,fixed,stream,combined_gain,stream_gain"
  for c in [Convention.main,.ordering] do
    for n in [3:8] do
      for mode in [:5] do KSparseStudy.run {profile := ⟨c,true⟩} s n mode
