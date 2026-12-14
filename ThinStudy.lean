import RCompress.Formats.Deflate.ThinRestore

open RCompress Deflate Deflate.Bind LZ Adler.Recover

namespace ThinStudy

def independent (js : List Nat) : Nat :=
  if js.any fun j => js.any fun y => js.any fun z =>
      j < y && y < z && y%2 != j%2 && z-j == 256 then 3
  else if js.any fun j => js.contains (j+1) then 2
  else if js.isEmpty then 0 else 1

def data (n salt : Nat) :=
  (List.range n).map fun i => UInt8.ofNat (i*i + 17*i + salt + i*salt/11)

def oracle : IO Unit := do
  let menu := [0,1,2,3,4,255,256,257,258,259,260]
  let mut groups := Array.replicate 4 0
  for m in [:2^menu.length] do
    let js := (menu.zipIdx.filter fun e => m.testBit e.2).map Prod.fst
    let p := choose js
    let l := p.positions.length
    let values := data js.length m
    let before := place 261 js values
    let keys := subsetBytes js before
    let masked := place 261 (keep js) keys
    let after := p.patch masked (Adler.digest before)
    unless l == independent js && keys.length+l == js.length && masked == p.mask before &&
        after == before do throw <| IO.userError "pattern"
    groups := groups.modify l (·+1)
  IO.println s!"{2^menu.length} layouts, {groups} by number of omissions"

def check (name : String) (h xs wire : Bytes) (dir : System.FilePath) : IO Unit := do
  let n := xs.length
  let some view := Bind.read (some h) 8 n wire | throw <| IO.userError "input"
  let compact := view.thin
  let base := view.issue
  let js := keysFor view
  let choice := choose js
  let some (id,ts) := peel 4 compact.wire | throw <| IO.userError "unpack"
  let selected := restoreDict id ts compact.side
  let expected := view.newDict
  unless compact.wire == base.wire && selected == expected &&
      compact.side.length + choice.positions.length == base.side.length &&
      decodeThin 8 n compact == some xs &&
      decodeThin 1 n {compact with side := compact.side++[0]} == none do
    throw <| IO.userError s!"restore {name}"
  let save (ext : String) (fields : Bytes) :=
    IO.FS.writeBinFile (dir / (name++ext)) ⟨fields.toArray⟩
  save ".zz" compact.wire
  save ".dict" (selected.getD [])
  save ".bin" xs
  save ".side" compact.side
  let coords := String.intercalate "+" (choice.positions.map toString)
  IO.println s!"{name},{n},{compact.wire.length},{base.side.length},{compact.side.length},{choice.positions.length},{coords}"
  (← IO.getStdout).flush

def sample (name : String) (h : Bytes) (ts : List Token) (dir : System.FilePath) : IO Unit := do
  let some xs := LZ.decode limits h ts | throw <| IO.userError "parse"
  let body := Wire.pack (fixedBlock true ts)
  check name h xs (Zlib.wrap (some h) 1 xs body) dir

def cases (dir : System.FilePath) : IO Unit := do
  sample "none" [] [.lit 65] dir
  sample "one" [17] [.copy 1 3] dir
  sample "two" [17,19] [.copy 2 5] dir
  for w in [0,1,257] do
    sample s!"triple-{w}" (data (w+257) 19) [.copy (w+257) 258] dir
  let h : Bytes := List.replicate 257 0
  for (name,x,y,z) in [("zero",0,0,0),("carry",0,241,255),("top",255,255,255)] do
    let src := put (put (put h 256 z) 1 y) 0 x
    sample name src [.copy 257 257] dir

def load (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

end ThinStudy

def main (args : List String) : IO Unit := do
  let dir::paths := args | throw <| IO.userError "ThinStudy --oracle | DIR [INPUT.zz...]"
  if dir == "--oracle" then ThinStudy.oracle else
    IO.FS.createDirAll dir
    IO.println "case,message,wire,values_before,values_after,saved,positions"
    if paths.isEmpty then ThinStudy.cases dir
    for path in paths do
      let key := (System.FilePath.mk path).withExtension ""
      ThinStudy.check (key.fileName.getD path) (← ThinStudy.load (key.toString++".dict"))
        (← ThinStudy.load (key.toString++".bin")) (← ThinStudy.load path) dir
