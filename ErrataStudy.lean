import RCompress.Spec.CorrectedStates
import RCompress.Spec.Apollo
import RCompress.Experiments.SixLiterals
import RCompress.Experiments.ChainStream
import RCompress.Experiments.ControlStreams
import RCompress.Formats.Zstd.HTTPGate
import RCompress.Pipeline.HeaderPacket

open RCompress Wire

namespace ErrataStudy
open Zstd Zstd.Literals Zstd.Literals.Lane

def block (last : Bool) (literals : Bytes) :=
  let payload := literals++[0]
  (Block.mk last 2 payload.length payload).bytes

def part (n : Nat) := fresh binary twoWeights true (List.replicate n 0)
def many (n : Nat) := reuse binary true (List.replicate n 0)
def standard (n : Nat) := magic++[0,0]++block true (part n)
def paired (n : Nat) := magic++[0,0]++block false (part n)++block true (many n)

def test : IO Unit := do
  let mut won := 0
  let wide := {http with maxWindow := 2^42}
  for wd in [:256] do
    let frame := HTTP.emptyFrame (UInt8.ofNat wd)
    let direct := Zstd.decode http 0 frame
    let pass := decide (wd ≤ 104)
    let result := if pass then some ([] : Bytes) else none
    unless direct == result && (Incremental.file http 0 (frame.map fun a => [a])) == result &&
        Zstd.decode wide 0 frame == some [] do throw <| IO.userError "descriptor"
    if pass then won := won+1
  let mut tables := 0
  for (t,w) in [(FSE.llTable,4),(FSE.mlTable,6),(FSE.ofTable,5)] do
    for value in [:2^w] do
      let bits := high w value
      unless (t.step 0 (bits++[true,false])) == some (0,value,[true,false]) &&
          (t.step 0 bits.dropLast).isNone do throw <| IO.userError "6441"
      tables := tables+1
  let some slots := Errata.history Zstd.initial (Errata.throughEight++[(1,0)])
    | throw <| IO.userError "6442"
  unless slots == Errata.states++[⟨2222,2221,1111⟩] do throw <| IO.userError "final row"
  let mut headers := 0
  let mut rejected := 0
  for k in [2,3] do
    for f in [1,2,3] do
      for n in [:17] do
        for m in [:17] do
          let encoded := pack (low 2 k ++ low 2 f ++ low (extent f) n ++ low (extent f) m)
          let result := Literals.readHeader (encoded++[37,90])
          let expected := if n ≥ 6 && m ≥ 6 then some (Literals.Header.mk k n m true,[37,90]) else none
          unless result == expected do throw <| IO.userError "7297"
          headers := headers+1
          if result.isNone then rejected := rejected+1
  for n in [6:33] do
    let plain : Bytes := List.replicate n 0
    let lb := minBytes true n
    unless (packStreams binary true plain).length == lb &&
        Zstd.decode http n (standard n) == some plain &&
        Zstd.decode http (2*n) (paired n) == some (plain++plain) do
      throw <| IO.userError s!"four lanes {n}"
  let mut best := 9999
  for w in [1:16] do
    let mass := 2^(15-w)
    for count in [343:1129] do
      let total := count+(if w == 8 then 0 else 1)
      if total*mass > 32768 then continue
      let mut space := 32768-total*mass
      let mut other := 0
      while space > 0 do
        space := space-2^(Nat.log2 space)
        other := other+1
      best := min best (587+total+other)
  unless best == 934 do throw <| IO.userError "5948"
  IO.println s!"{won} HTTP windows, {tables} FSE transitions, {slots.length} offset rows, {headers} headers, {rejected} rejected, {best} positions"

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let save (name ext : String) (wire source : Bytes) := do
    IO.FS.writeBinFile (dir / (name++"."++ext)) ⟨wire.toArray⟩
    IO.FS.writeBinFile (dir / (name++".bin")) ⟨source.toArray⟩
    IO.println s!"{name},{ext},{wire.length},{source.length}"
  IO.println "name,format,bytes,output"
  let message : Bytes := [65,112]
  for (name,h) in [("apollo",Experiments.Wrappers.metadata),("uppercase",Gzip.Errata.other)] do
    let wire := Gzip.wrap h message (Deflate.store message)
    unless Gzip.decode message.length wire == some message do throw <| IO.userError "7517"
    save name "gz" wire message
  let some std := Brotli.standard | throw <| IO.userError "standard"
  for (name,ext,wire) in [("repeat16",false,Brotli.Run.Extreme.Controls.a.bytes),
      ("repeat17",false,Brotli.Run.Extreme.Controls.b.bytes),
      ("both",true,Brotli.Run.Extreme.frame)] do
    unless Brotli.decode std.context (Brotli.ordinary std) ext 1 wire == some [0] &&
        Brotli.Micro.Split.run std.context (Brotli.ordinary std) ext 1 24 1
          (wire.map fun b => [b]) == some [0] do throw <| IO.userError "chain"
    save name "br" wire [0]
  for i in [103,104,105] do save s!"window{i}" "zst" (HTTP.emptyFrame i) []
  for n in [6,7,8,9,16,28,29,32] do
    save s!"fresh{n}" "zst" (standard n) (List.replicate n 0)
    save s!"reuse{n}" "zst" (paired n) (List.replicate (2*n) 0)

end ErrataStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => ErrataStudy.test
  | ["--vectors",dir] => ErrataStudy.vectors dir
  | _ => throw <| IO.userError "ErrataStudy --vectors DIR | --oracle"
