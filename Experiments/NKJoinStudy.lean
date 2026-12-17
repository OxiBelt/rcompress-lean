import RCompress.Formats.Container.Profiles.PayloadOnce

namespace Experiments.NKJoinStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "generator,files,trialCaps,replies,accepted,refused"
  let sink : Container.Stream.Sink (Nat × Nat) (Nat × Nat × Nat) :=
    { beginFrame := fun b => some (b.toNat,0)
      push := fun z x => if x.chunk.payloadSize == 7 then none else some (z.1,z.2+1)
      close := fun sz z => some (z.1,z.2,sz) }
  for c in [Convention.main,.ordering] do
    let name := if c == .main then "main" else "ordering"
    let cases := Container.Stream.LayoutTests.files ⟨c,false⟩
    let mut ok := 0
    let mut bad := 0
    for (_,xs) in cases do
      for cap in [0,1,3,6,7,8,32,4096] do
        let packets := xs.map (fun b => [b])
        let result := (share sink).packets cap packets
        for p in profiles do
          let original := (sink.checked p).packets cap packets
          unless Profiles.select p result == original do throw <| IO.userError "shared sink"
          if original.isSome then ok := ok+1 else bad := bad+1
    IO.println s!"{name},{cases.length},8,{ok+bad},{ok},{bad}"

end Experiments.NKJoinStudy
