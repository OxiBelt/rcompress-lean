import RCompress.Formats.Deflate.BindReceive
import RCompress.Formats.Zlib.ZlibCopy

open RCompress Deflate Deflate.Bind

namespace BindStudy

def load (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

def body (stream : Bytes) (preset : Bool) :=
  let n := if preset then 6 else 2
  (stream.drop n).take (stream.length-n-4)

def report (dir : System.FilePath) (name : String) (dict xs wire : Bytes) : IO Unit := do
  let some view := Bind.read (some dict) 8 xs.length wire | throw <| IO.userError s!"input {name}"
  let b := view.issue
  let hist := view.newDict
  let seed := hist.getD []
  let credit := LZ.Credit.bill view.tokens
  let newBody := body b.wire hist.isSome
  unless newBody == view.raw && body wire view.header.preset == view.raw &&
      b.side.length == (LZ.Credit.indices view.tokens).length && seed.length == credit.seed do
    throw <| IO.userError "preserve"
  unless receive 8 xs.length b == some xs do throw <| IO.userError "recover"
  let save (ext : String) (data : Bytes) :=
    IO.FS.writeBinFile (dir / (name++ext)) ⟨data.toArray⟩
  save ".zz" b.wire
  save ".dict" seed
  save ".bin" xs
  save ".side" b.side
  IO.println s!"{name},{dict.length},{xs.length},{wire.length},{b.wire.length},{credit.seed},{b.side.length},{view.header.window},{view.newHead.window}"
  (← IO.getStdout).flush

def data (n : Nat) := (List.range n).map fun i => UInt8.ofNat (i+81+i*i/3)

def cases (dir : System.FilePath) : IO Unit := do
  for (m,d,n) in [(1,1,3),(2,2,258),(3,3,3),(9,6,4),(900,257,5),
      (65536,32768,3),(65536,32768,258),(65537,217,258)] do
    let h := data m
    let some wire := Zlib.Symbolic.encode true h d n | throw <| IO.userError "source"
    let xs := ((LZ.appendCopy h.toArray d n).extract h.length (h.length+n)).toList
    report dir s!"d{d}-n{n}" h xs wire
    let some b := send (some h) 1 n wire | throw <| IO.userError "send"
    unless b.side.length == min d n &&
        (send none 1 n wire).isNone && (send (some h) 8 (n-1) wire).isNone &&
        (send (some h) 8 n (wire.modify (wire.length-1) (· ^^^ 1))).isNone &&
        (send (some h) 8 n (wire.modify 2 (· ^^^ 1))).isNone &&
        (receive 8 n {b with side := b.side.tail}).isNone &&
        (receive 8 n {b with side := b.side++[0]}).isNone &&
        (receive 8 n {b with side := b.side.modify 0 (· ^^^ 1)}).isNone &&
        (receive 8 (n-1) b).isNone do throw <| IO.userError "invalid controls"
  let h := data 1024
  for n in [0,77] do
    let xs := data n
    report dir s!"unused-{n}" h xs (Zlib.wrap (some h) 2 xs (store xs))
    report dir s!"bare-{n}" h xs (Zlib.encode xs)

end BindStudy

def main (args : List String) : IO Unit := do
  let dir::streams := args | throw <| IO.userError "BindStudy DIR [INPUT.zz...]"
  IO.FS.createDirAll dir
  IO.println "case,original_dict,message,original_wire,new_wire,restored_dict,side_bytes,old_window,new_window"
  if streams.isEmpty then BindStudy.cases dir
  for path in streams do
    let key := (System.FilePath.mk path).withExtension ""
    let orig ← BindStudy.load path
    let dict ← BindStudy.load (key.toString++".dict")
    let xs ← BindStudy.load (key.toString++".bin")
    BindStudy.report dir (key.fileName.getD "test") dict xs orig
