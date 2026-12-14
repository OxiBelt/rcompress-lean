import RCompress.Experiments.ControlStream

open RCompress Wire Brotli Bridge

namespace BSwitchStudy

def test (s : Standard) (dir : System.FilePath) (b : Bool) : IO Unit := do
  let src := ordinary s
  let bits := Extreme.packet b
  let trail := [true,false,true,false]
  let some (p,r) := (scan b).run (bits ++ trail) | throw <| IO.userError "scan"
  let some (q,t) := (scan (!b)).run (p.wire (!b) ++ trail) | throw <| IO.userError "inverse"
  let file := Extreme.wire b
  let expected := Limit.Peak.source
  unless r == trail && t == trail && p.growth == 2048 && p.wire (!b) == Extreme.packet (!b) &&
      q.wire b == bits && decode s.context src b expected.length file == some expected &&
      (decode s.context src b (expected.length-1) file).isNone do
    throw <| IO.userError "transfer"
  let id := if b then "extended" else "ordinary"
  IO.FS.writeBinFile (dir / (id ++ ".br")) ⟨file.toArray⟩
  IO.println s!"{id},{p.books.length},{identifiers p.plans},{bits.length},{p.growth},{file.length},{expected.length}"

end BSwitchStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "output directory"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (System.FilePath.mk dir / "expected.bin") ⟨Limit.Peak.source.toArray⟩
  IO.println "mode,books,identifiers,header_bits,growth,wire,output"
  for b in [false,true] do
    BSwitchStudy.test std dir b
