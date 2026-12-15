import RCompress.Formats.Container.AddressAlias

open RCompress RCompress.Container Placement Transport
namespace NAliasStudy

def hex (b : UInt8) : String :=
  let table := "0123456789abcdef".toList
  String.ofList [table[b.toNat/16]!,table[b.toNat%16]!]

def test (s : Brotli.Standard) (c : Convention) (chunk early : Bool) (n : Nat) : IO Unit := do
  let p : Policy := {profile := ⟨c,false⟩}
  let r : Ref := ⟨false,if chunk then .chunk 30 else .resource 30⟩
  let h := {Alias.useHeader with codec := Codec.shared n [r]}
  let body := Shared.encode #[67,68] 2 n
  let ps := Alias.pieces.take 3 ++ [.item h body]
  let gap := Batch.gap ps (if early then ps.length else 0)
  let some wire := gap.emit p.profile | throw <| IO.userError "placement"
  if n == 2 && !chunk then
    unless wire == Alias.wire p.profile early do throw <| IO.userError "witness"
  let expected := LZ.periodic (Alias.result early) 2 n
  let some output := unpack p s (n+4) wire | throw <| IO.userError "read"
  unless output == [expected] && (Transport.threshold ps == 31) do
    throw <| IO.userError "dictionary"
  for i in [:wire.length+1] do
    let parts := [wire.take i,[],wire.drop i]
    let z := Stream.Packed.decode true p s (n+4) Stream.full parts
    unless z.map (fun x => (x.1.visible,x.2)) == some ([expected],0) do
      throw <| IO.userError "packet"
  let member := (Transport.plan ps).any (fun a => a.query == gap.back.length)
  unless !early || !member do throw <| IO.userError "stale pointer was selected"
  IO.println s!"{c == .ordering},{chunk},{early},{n},{gap.pos},{wire.length},{member},{String.join (body.map hex)},{String.join (expected.map hex)},{String.join (wire.map hex)}"

end NAliasStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,chunk,early,output_length,position,bytes,selected,shared_body,visible,hex"
  for c in [Convention.main,.ordering] do
    for chunk in [false,true] do
      for early in [true,false] do
        for n in [2,16] do NAliasStudy.test std c chunk early n
