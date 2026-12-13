import RCompress.Experiments.HeadTrace
import RCompress.Cost.InputBound
import RCompress.Formats.Brotli.Builtin

open RCompress Wire Brotli

namespace InputStudy
open Micro Limit.Peak.Offset

def short (std : Standard) : IO Unit := do
  let src := ordinary std
  let mut accepted := 0
  let mut early := 0
  let mut opened := 0
  for ext in [false,true] do
    for lo in [:256] do
      let a : Bytes := [UInt8.ofNat lo]
      let fromHead := Capped.receive 1 (some ⟨#[],initial std.context src ext 4⟩) a
      unless finalize fromHead == decode std.context src ext 4 a do throw <| IO.userError "single"
      for hi in [:256] do
        let b : Bytes := [UInt8.ofNat hi]
        let expected := decode std.context src ext 4 (a++b)
        let split := Capped.receive 1 fromHead b
        unless finalize split == expected && Capped.run std.context src ext 4 2 [a++b] == expected do
          throw <| IO.userError "two-byte test"
        if expected.isSome then accepted := accepted+1
        if split.isNone then early := early+1
        else opened := opened+1
  IO.println s!"131072 two-byte streams, {accepted} accepted, {early} early failures, {opened} open"

def test (std : Standard) (dir : System.FilePath) (large : Bool) : IO Unit := do
  let src := ordinary std
  let x := pack (lead large)
  let y := pack (resumeAt large)
  let wire := x++y
  let zeros := expected large
  let k := zeros.length
  unless wire == framed large && decode std.context src large k wire == some zeros do
    throw <| IO.userError "wire"
  let name := if large then "large-cut" else "small-cut"
  IO.FS.writeBinFile (dir / (name++".br")) ⟨wire.toArray⟩
  IO.FS.writeBinFile (dir / (name++".bin")) ⟨zeros.toArray⟩
  let begin := initial std.context src large k
  let some a := Capped.receive 17 (some ⟨#[],begin⟩) x | throw <| IO.userError "cut"
  let bits := a.current.suffix.length
  unless bits == Limit.ceiling large-1 && a.current.suffix == stalled large &&
      bits+1 == limit a.current.node && a.output.toList == inserted large && !a.current.eof do
    throw <| IO.userError "checkpoint"
  let final := Capped.receive 17 (some a) y
  unless finalize final == some zeros && (Capped.receive 17 final [0]).isNone do
    throw <| IO.userError "resume or end"
  let bad := pack (base large ++ List.replicate (Limit.ceiling large + 15) true)
  let baseCase := receive 17 (some ⟨#[],begin⟩) bad
  let failed := Capped.receive 17 (some ⟨#[],begin⟩) bad
  unless failed.isNone && baseCase.isSome && (finalize baseCase).isNone do
    throw <| IO.userError "overfull"
  IO.FS.writeBinFile (dir / (name++".bad")) ⟨bad.toArray⟩
  IO.println s!"{large},{x.length},{y.length},{bits},{a.output.size},{k},{bad.length}"

end InputStudy

def main (args : List String) : IO Unit := do
  let some std := standard | throw <| IO.userError "tables"
  match args with
  | ["--oracle"] => InputStudy.short std
  | ["--cuts",dir] =>
    IO.FS.createDirAll dir
    IO.println "extended,prefixBytes,restBytes,stalledBits,firstOutput,output,invalidBytes"
    for flag in [false,true] do InputStudy.test std dir flag
  | _ => throw <| IO.userError "InputStudy --oracle | --cuts DIR"
