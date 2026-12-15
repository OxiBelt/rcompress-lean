import RCompress.Formats.Container.HeaderAdmission

open RCompress RCompress.Container RCompress.Container.Stream

namespace QGuardStudy

def variants (d : Directory) : List (String × Directory) :=
  let first := d.entries.headD ⟨0,[]⟩
  let edits : List (String × Entry) :=
    [("past",{first with ptr := 0}),
     ("empty",{first with head := []}),
     ("tiny",{first with head := [1,2]}),
     ("bad-length",{first with head := [0,2,0,0]}),
     ("cap",{first with head := [0xFF,0x7F,2,0,0]}),
     ("visibility",{first with head := first.head.modify 3 (· ^^^ 1)}),
     ("broken-varint",{first with head := List.replicate 9 128})]
  [("original",d),("overlap",{d with entries := d.entries.modify 1 (fun e => {e with ptr := first.ptr+1})})] ++
    edits.map fun (label,row) => (label,{d with entries := row::d.entries.tail})

def test (s : Brotli.Standard) (p : Profile) (n cap : Nat) : IO Unit := do
  let ps := (List.range n).map fun i => Store.piece (List.replicate (i%12) (UInt8.ofNat i))
  let split := Placement.Split.mk [] ps
  let some d := split.pick | throw <| IO.userError "placement"
  let endAt := ps.flatMap Chunk.put ++ Chunk.put (.footer split.footer)
  let policy : Policy := {profile := p}
  let mut tried := 0
  let mut ready := 0
  let mut early := 0
  let mut accepted := 0
  let mut later := 0
  for (label,dir) in variants d do
    let stub := Frame.put (p.convention.encode true) [.directory dir]
    let waits := ((Fused.driver policy s 4096 cap).offer (.header Frame.signature) stub).isSome
    let live := ((Forecast.driver policy s 4096 cap).offer (.header Frame.signature) stub).isSome
    let test := Forecast.check cap stub.length dir.entries
    let parts := [stub,[],endAt]
    let got := Forecast.decode policy s 4096 cap parts
    unless live == (waits && test) && got == Extraction.decode policy s 4096 cap parts &&
        Forecast.decode policy s 4096 cap ((stub++endAt).map fun b => [b]) == got do
      throw <| IO.userError "preflight"
    if label == "original" && cap == Stream.full then
      unless got.isSome do throw <| IO.userError "valid file"
    if label == "visibility" && waits then
      unless live && got.isNone do throw <| IO.userError "necessary only"
    tried := tried+1
    if waits then ready := ready+1
    if waits && !live then early := early+1
    if live && got.isNone then later := later+1
    if got.isSome then accepted := accepted+1
  IO.println s!"{p.convention == .ordering},{n},{cap},{tried},{ready},{early},{later},{accepted}"

end QGuardStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,rows,cap,streams,after_directory,early_fail,later_fail,accepted"
  for c in [Convention.main,.ordering] do
    for n in [2,4,8,16,64,128] do
      for cap in [48,256,Stream.full] do QGuardStudy.test std {convention := c} n cap
