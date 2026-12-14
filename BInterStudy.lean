import RCompress.Formats.Brotli.ReadModeRow
import RCompress.Formats.Brotli.Metadata
import RCompress.Experiments.ControlPeak

open RCompress Wire Brotli Bridge

namespace BInterStudy

def tiny (b over : Bool) : Bits :=
  let n := if b then 140 else 64
  let ids := [16,if over then 64 else 63]
  Uniform.finalHeader 3 ++ Uniform.controls false ++ Uniform.leaf 256 65 ++
    Uniform.leaf 704 136 ++ (Recipe.short ids false).emit n ++ [false,false]

def data (p : Nat) (b : Bool) : List (String × Bits) :=
  [("done",stop),("raw",rawBlock p [0,65,128,255]),
   ("skip",Meta.chunk false p []),("metadata",Meta.chunk true p [42,43,44]),
   ("match",tiny b false)]

def tail := [false,true,true,false,true]

def row (e : Environment) (p : Nat) (name : String) (xs : Bits) : IO Unit := do
  let some (last,out,r) := readMeta e p {} 4 (xs++tail) | throw <| IO.userError name
  let some part := readRow e p {} 4 (xs++tail) | throw <| IO.userError name
  unless part.value.1 == last && part.output == out && r == tail && part.rest == r &&
      part.value.2.bits e.large p == xs do throw <| IO.userError "source"
  let mut rejects := 0
  for i in [:xs.length] do
    let clipped := xs.take i
    unless (readMeta e p {} 4 clipped).isNone && (readRow e p {} 4 clipped).isNone do
      throw <| IO.userError "short prefix"
    rejects := rejects+1
  if out.bytes.size > 0 then
    unless (readRow e p {} (out.bytes.size-1) xs).isNone do throw <| IO.userError "credit"
    rejects := rejects+1
  let mut shorter := 0
  let mut longer := 0
  let mut rejected := 0
  for b in [false,true] do
    for q in [:8] do
      let dest := reframe e 1008 b
      let next := part.value.2.bits b q
      let some (flag,y,rest) := readMeta dest q {} 4 (next++tail)
        | throw <| IO.userError "target"
      let some back := readRow dest q {} 4 (next++tail)
        | throw <| IO.userError "reverse"
      unless flag == last && y == out && rest == r && back.output == y && back.rest == rest &&
          back.demand == part.demand && back.value.2.bits e.large p == xs do
        throw <| IO.userError "reverse edit"
      if next.length < xs.length then shorter := shorter+1
      if xs.length < next.length then longer := longer+1
      unless readMeta dest q {} 4 (xs++tail) == some (last,out,r) do
        rejected := rejected+1
  IO.println s!"{name},{e.large},{p},{xs.length},{out.bytes.size},{part.demand},{rejects},{shorter},{longer},{rejected}"

end BInterStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.println "kind,large,phase,bits,output,demand,negative,shorter,longer,naive_failed"
  for b in [false,true] do
    let e : Environment := ⟨std.context,Brotli.ordinary std,65520,b⟩
    for p in [:8] do
      for (name,xs) in BInterStudy.data p b do
        BInterStudy.row e p name xs
      if b then
        let xs := BInterStudy.tiny true true
        let some (true,h,[]) := readMeta e p {} 3 xs | throw <| IO.userError "support witness"
        unless h.bytes == #[65,65,65] && (readRow e p {} 3 xs).isNone do
          throw <| IO.userError "unused symbol"
