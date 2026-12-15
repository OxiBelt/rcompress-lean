import RCompress.Formats.Gzip.ExtraWriter

open RCompress Gzip Deflate.Training
namespace GRecordStudy

def modes : List (String × List Subfield) :=
  let f := Subfield.mk 0 255 [0,1,0,255]
  [("empty",[]),("multiple",[f,⟨65,112,[]⟩,f]),
   ("mass",Subfields.exampleOf 0 65531),
   ("count",Subfields.exampleOf 16382 3)]

def bad (p : Source) : IO Unit := do
  let m : Metadata := { base := { flags := 4 } }
  for item in [{ m with fields := [⟨65,0,[]⟩] },
      { m with fields := Subfields.exampleOf 16382 4 },
      { m with fields := [Subfields.padding 65536] },
      { m with fields := [Subfields.padding 0], base := {} },
      { m with base := { time := 2^32 } },{ m with base := { flags := 32 } },
      { m with name := [97] },{ m with comment := [97] },
      { m with base := { flags := 8 }, name := [97,0] },
      { m with base := { flags := 16 }, comment := [0] }] do
    unless (Metadata.write p item []).isNone do throw <| IO.userError "validation"
  for data in [[1],[1,0,0,0],[65,112,1,0],[65,112,0,0,255]] do
    let h : Header := { base := { flags := 6 }, extra := data }
    let raw := wrap h [] [3,0]
    unless decode 0 raw == some [] && (Metadata.receive 0 raw).isNone do
      throw <| IO.userError "separate interfaces"

def emit (dir : System.FilePath) (p : Source) (i : Nat) : IO Unit := do
  let b : Base := { flags := UInt8.ofNat i, time := 123456789 }
  let msg : Bytes := List.replicate (i*17+3) (UInt8.ofNat (65+i%26)) ++ [10,104,105,10]
  for (kind,fields) in (if b.flag 2 then modes else [("none",[])]) do
    let m : Metadata := ⟨b,fields,if b.flag 3 then [97,98,99] else [],
      if b.flag 4 then [65,10,201] else []⟩
    let some data := Metadata.write p m msg | throw <| IO.userError "write"
    let tail : Bytes := [31,139,8]
    let result := Metadata.receive msg.length (data++tail)
    unless result == some (m,msg,tail) && decode msg.length data == some msg &&
        (Metadata.receive (msg.length-1) data).isNone do throw <| IO.userError "read"
    let stem := s!"{i}-{kind}"
    IO.FS.writeBinFile (dir / (stem++".gz")) ⟨data.toArray⟩
    IO.FS.writeBinFile (dir / (stem++".bin")) ⟨msg.toArray⟩
    IO.println s!"{i},{kind},{fields.length},{Subfields.mass fields},{msg.length},{m.lower.bytes.length},{data.length}"

end GRecordStudy

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "output directory"
  let p := greedy 4096 4
  GRecordStudy.bad p
  IO.FS.createDirAll path
  IO.println "flags,layout,records,data,message,header,member"
  for i in [:32] do GRecordStudy.emit path p i
