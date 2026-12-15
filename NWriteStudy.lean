import RCompress.Formats.Container.ArchiveSelection

open RCompress RCompress.Container Placement Experiments.Box Transport.Writer
namespace NWriteStudy

def workloads : List (String × List Piece × Nat × Nat) :=
  let x := Experiments.Interrupt.five
  [("alias",Transport.Alias.pieces,6,1),
   ("credit",Transport.Alias.pieces,5,3),
   ("early-directory",[.directory ⟨0,[]⟩,Store.piece []],1,2),
   ("raw",[Store.piece [0,1,2,3]],4,1),
   ("stale-header",[.content Store.header [2,0,1] [65]],1,2),
   ("malformed-padding",[.padding (2^63)],0,2),
   ("continuation",[data .first (x.take 10) (.br 2),.padding 2,
      data .last (x.drop 10) (.keep 3)],5,1),
   ("mixed",annotated Access.Examples.key,4096,1),
   ("empty",[],0,0),
   ("hundred",List.replicate 100 (Store.piece []),0,1)]

def test (p : Policy) (s : Brotli.Standard) (name : String) (ps : List Piece) (k expected : Nat) :
    IO Unit := do
  let label := p.profile.convention == .ordering
  match openSource p s k ps with
  | .error e =>
    let status := match e with
      | .source => 2
      | .execution => 3
      | .unavailable => 4
    unless status == expected do throw <| IO.userError "refusal"
    IO.println s!"{label},{name},{status},0,0,0,0,0"
  | .ok checked =>
    let menu := checked.menu
    let n := menu.sites.length
    unless (if n == 0 then 0 else 1) == expected do throw <| IO.userError s!"menu {name}"
    if n == 0 then IO.println s!"{label},{name},0,0,0,0,0,0"
    for i in [:n] do
      let .ok (price,bytes) := checked.write i | throw <| IO.userError "write"
      let parts := [bytes.take price.available,[],bytes.drop price.available]
      for guarded in [true,false] do
        let some (arch,left) := Stream.Packed.decode guarded p s k Stream.full parts
          | throw <| IO.userError "decode"
        unless arch.visible == menu.original.visible && left == menu.remaining &&
            bytes.length == price.bytes && Stream.Pressure.cost p s k Stream.full bytes == price.queue do
          throw <| IO.userError "claim"
      IO.println s!"{label},{name},1,{n},{i},{price.bytes},{price.available},{price.queue}"
    match checked.write n with
    | .error .unavailable => pure ()
    | _ => throw <| IO.userError "out of bounds"

end NWriteStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,source,status,menu,index,file,available,peak"
  for c in [Convention.main,.ordering] do
    for (name,ps,k,expected) in NWriteStudy.workloads do
      NWriteStudy.test {profile := ⟨c,false⟩,key := some Access.Examples.key} std name ps k expected
