import RCompress.Formats.Container.RunTransfer

open RCompress RCompress.Container Experiments.Box

namespace NRunStudy

def workloads : List (String × List Piece) :=
  let file := (Shared.File.mk [65,66] {}).put
  let withRef := fun kind => data .whole (Shared.encode #[65,66] 2 9) (.shared 9 [⟨false,kind⟩])
  let supplied := Store.piece [65,66]
  let first := data .first [65]
  let last := data .last [66]
  [("test",[supplied,withRef (.chunk 5)]),
   ("complete",[first,last,withRef (.resource 5)]),
   ("invalid",[first,withRef (.resource 5),last]),
   ("forward",[withRef (.resource 5),supplied]),
   ("dictionary",[Store.piece file,
      data .whole (Shared.encode #[65,66] 2 9) (.shared 9 [⟨true,.resource 5⟩])]),
   ("break",[data .whole [] (.keep 0)]),
   ("all",annotated Access.Examples.key)]

def test (p : Policy) (s : Brotli.Standard) (name : String) (ps : List Piece) : IO Unit := do
  let rows := Builder.rows ps
  let mut good := 0
  let mut tests := 0
  let mut changed := 0
  for k in [0,1,2,8,10,11,21,50,512] do
    for cut in [0,5,6,9,10,15,32,64,128,256] do
      for width in [1,3,9,128,16384] do
        let f := Transport.shift cut width
        let old := Transport.finish p s k rows
        let moved := Transport.finish p s k (rows.map (Transport.located f))
        let stale := Transport.finish p s k (rows.map fun a => {a with offset := f a.offset})
        unless moved == old.map (Transport.publish f) do throw <| IO.userError "execution"
        if let some (a,j) := old then
          unless moved.map (fun x => (x.1.visible,x.2)) == some (a.visible,j) do
            throw <| IO.userError "visible"
          good := good+1
        if stale != moved then changed := changed+1
        tests := tests+1
  IO.println s!"{name},{ps.length},{p.key.isSome},{tests},{good},{changed}"

end NRunStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "case,chunks,key,checks,accepted,stale_changed"
  for key in [none,some Access.Examples.key] do
    for (name,ps) in NRunStudy.workloads do NRunStudy.test {key := key} s name ps
