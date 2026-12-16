import RCompress.Formats.Brotli.Reference.CommandTail

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "distance,large,length,context,tag,extra,command,rest"
  for d in [1,2,4,16,17,48,49,112,113,65536,67108861,ordinaryMax,ordinaryMax+1,2^62,addressMax] do
    let c := Singleton.choose d
    let src : Sources := {staticLists := []}
    let e := environment contextTables src c.window
    for n in [4:32] do
      let tail := [true,false,false,true]
      let some (op,rest) := (plan e (c.tables n) {} {} 1).run (c.data n++tail)
        | throw <| IO.userError "parse"
      let some r := op.reference | throw <| IO.userError "command"
      unless op.literals.isEmpty && r == c.ref d n && rest == tail do
        throw <| IO.userError "reference"
      IO.println s!"{d},{c.window.large},{n},{r.context},{r.tag},{c.tail.length},{(c.data n).length-c.tail.length},{rest.length}"
