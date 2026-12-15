import RCompress.Formats.Deflate.ExchangeTraining

open RCompress Deflate Deflate.Describe Transpose LZ Wire

namespace XChooseStudy
open Iterate

def emit (dir : System.FilePath) (name : String) (xs : Bytes) :=
  IO.FS.writeBinFile (dir / name) ⟨xs.toArray⟩

def test (dir : System.FilePath) (name : String) (xs : Bytes) : IO Unit := do
  let ts := (Training.shortest 65536 16).tokens [] xs
  let b := Training.train ts
  let some original := Zeros.pick (batches (Joint.input b)) | throw <| IO.userError "fields"
  let p := Joint.Raw original.fields
  let bits := Transpose.wire b ts
  let bytes := (Describe.raw Zeros.coder ts).length
  let index := Iterate.counts b ts
  let base := Transpose.objective p b ts
  let mut rows : List (String × Iterate.Cost) := []
  for fuel in [0,1,4,24] do
    let r := tune fuel ts
    let e := Iterate.output r.book ts
    let full := Transpose.wire r.book ts
    let score := Transpose.objective p r.book ts
    let some held := Describe.prepare .complete r.book original.fields
      | throw <| IO.userError "reuse"
    let gross := 3+held.length+Transpose.size r.book ts
    let gz := Gzip.wrap {} xs e
    let zz := Zlib.wrap none 2 xs e
    let tail : Bytes := [94,58,99]
    unless score+r.saving == base && gross+r.saving == bits && full ≤ gross &&
        e.length+r.saving/8 ≤ bytes && r.moves ≤ r.saving && r.moves ≤ r.calls &&
        r.calls ≤ fuel && r.scores ≤ 5406*r.calls &&
        Gzip.readMember xs.length (gz++tail) == some (xs,tail) &&
        Zlib.read none xs.length (zz++tail) == some (xs,tail) do
      throw <| IO.userError "roundtrip"
    if fuel == 24 then
      let q := Iterate.prepare p r.book index
      let moves := pool r.book
      let candidates := Iterate.retain q r.book
      let best := fun ls => ((q.pick ls).map q.price).getD 0
      unless best moves == best candidates && (r.moves == fuel || 0 ≤ best moves) do
        throw <| IO.userError "stationary"
      emit dir (name++".data") xs
      emit dir (name++".gz") gz
      emit dir (name++".zz") zz
    let record := s!"{name},{fuel},{xs.length},{ts.length},{r.moves},{r.calls},{r.scores},{r.saving},{bits},{full},{bytes},{e.length},{r.peak}"
    unless r.peak ≤ 5406 && r.peak ≤ r.scores do throw <| IO.userError "peak"
    rows := (record,⟨e.length,r.calls,r.scores,r.peak⟩)::rows
  for (record,cost) in rows.reverse do
    IO.println s!"{record},{Iterate.keep (rows.map Prod.snd) cost}"
  (← IO.getStdout).flush

end XChooseStudy

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ".lake/xchoose"
  IO.FS.createDirAll dir
  IO.println "input,fuel,source,tokens,moves,rounds,offers,forecast_bits,initial_bits,tuned_bits,initial_bytes,tuned_bytes,peak,pareto"
  if args.length ≤ 1 then
    for (name,xs) in Iterate.fixtures do XChooseStudy.test dir name xs
  else
    for name in args.tail do
      XChooseStudy.test dir ((System.FilePath.mk name).fileName.getD "file")
        (← IO.FS.readBinFile name).toList
