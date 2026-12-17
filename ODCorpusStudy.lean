import RCompress.Algorithms.Reservation.GrowthVectors
import RCompress.Algorithms.Reservation.CanterburyPlans
import RCompress.Algorithms.Reservation.CompactGap
import RCompress.Algorithms.Reservation.CompactFrames
import RCompress.Algorithms.Reservation.CompactWrapper
import RCompress.Algorithms.Reservation.ReplayCoverage

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Scheduled
open RCompress.LZ.Reservation.Compact.Deflate.Survey

namespace Coverage

def title := "file,format,level,wire,bytes,tokens,width,policy,transfers,growth,slots,full,compact,saved,strict,peak,staged,front"

def name : Strategy → String
  | .terminal => "terminal"
  | .minimax => "minimax"
  | .powers => "powers"

def reportBody (file format level : String) (xs raw : Bytes) : IO Unit := do
  let .done ts [] := (RCompress.Deflate.Live.tokens .complete 8 raw).1 |
    throw <| IO.userError s!"body {file} {format} {level}"
  let some (out,measured) := report .powers 256 xs.length ts |
    throw <| IO.userError s!"run {file} {format} {level}"
  unless out == xs && measured == price .powers 256 ts do throw <| IO.userError "baseline"
  let tokenCount := ts.length
  for width in [32,127,128,256,512,1024,4096] do
    let mut rows := #[]
    for p in [Strategy.terminal,.minimax,.powers] do
      let charges := price p width ts
      let bill := Compact.Deflate.Survey.sum charges
      let staged := max bill.staging (out.length-bill.delivered)
      let cuts := charges.length
      unless bill.before == bill.after+bill.saved && bill.delivered ≤ out.length &&
          staged ≤ width*258 && cuts+1 == max 1 ((tokenCount+width-1)/width) &&
          (width > 127 || bill.saved == 0) do throw <| IO.userError "bound"
      rows := rows.push (p,cuts,bill,staged)
    for (p,cuts,bill,staged) in rows do
      let dominates := rows.any fun other =>
        let b := other.2.2.1
        let here := [bill.growth,bill.slots,bill.after,bill.peak]
        let there := [b.growth,b.slots,b.after,b.peak]
        (there.zip here).all (fun z => z.1 ≤ z.2) && there.sum < here.sum
      IO.println s!"{file},{format},{level},{raw.length},{xs.length},{tokenCount},{width},{name p},{cuts},{bill.growth},{bill.slots},{bill.before},{bill.after},{bill.saved},{bill.reduced},{bill.peak},{staged},{!dominates}"

def emit (file format level : String) (wire expected : Bytes) (result : Option Bytes) :
    IO Unit := do
  unless result == some expected do throw <| IO.userError s!"decode {file} {format} {level}"
  IO.println s!"{file},{format},{level},{wire.length},{expected.length},,,,,,,,,,,,,"
  (← IO.getStdout).flush

def read (path : String) : IO Bytes := do
  return (← IO.FS.readBinFile path).data.toList

def corpus (s : Brotli.Standard) (path : String) : IO Unit := do
  let file := (System.FilePath.mk path).fileName.getD path
  let xs ← read path
  let n := xs.length
  for level in [1,6,9] do
    let raw ← read s!"{path}.{level}.raw"
    let gz ← read s!"{path}.{level}.gz"
    let z ← read s!"{path}.{level}.zz"
    let some (_,body) := Gzip.readHeader gz | throw <| IO.userError "gzip opening"
    unless body.take (body.length-8) == raw do throw <| IO.userError "gzip body"
    let some (h,rest) := Zlib.Header.read z | throw <| IO.userError "zlib opening"
    unless !h.preset && h.window == 32768 do throw <| IO.userError "preset or scaled window"
    let zz := rest.take (rest.length-4)
    let label := toString level
    emit file "deflate" label raw xs (Compact.Deflate.inflate .minimax 512 8 n raw)
    emit file "gzip" label gz xs (Compact.Deflate.Archive.decode .terminal 1024 8 n gz)
    emit file "zlib" label z xs (Compact.Deflate.WrappedFile.decode .minimax 512 8 none n z)
    reportBody file "gzipBody" label xs raw
    reportBody file "zlibBody" label xs zz
  for level in ["1","3","9","19","w14"] do
    let wire ← read s!"{path}.{level}.zst"
    emit file "zstd" level wire xs (Compact.Zstd.decode .powers Zstd.http n wire)
  for quality in [0,4,6,11] do
    let wire ← read s!"{path}.{quality}.br"
    let packets := Brotli.Growth.Study.packets 512 wire
    emit file "brotli" (toString quality) wire xs
      (Brotli.Growth.Trim.decode ⟨.terminal,n⟩ s.context (Brotli.ordinary s) false packets)
  let head := (path.dropEnd 4).toString ++ ".head"
  let dict ← read (head ++ ".shared")
  let wire ← read (head ++ ".dict.br")
  let cut := xs.take 2048
  emit file "shared" "9" wire cut
    (Brotli.Growth.Trim.shared ⟨.minimax,cut.length⟩ s false dict
      (Brotli.Growth.Study.packets 7 wire))

end Coverage

def main (args : List String) : IO Unit := do
  IO.println Coverage.title
  if args.isEmpty then
    let license := (← IO.FS.readBinFile "LICENSE").data.toList
    for v in Reference.cases do
      Coverage.reportBody "LICENSE" "gzipBody" (toString v.size) (license.take v.size) (Reference.raw v)
    let copies := 515
    let ts := Token.lit 77 :: List.replicate copies (.copy 1 258)
    Coverage.reportBody "maxCopy" "trained" "258" (List.replicate (1+copies*258) 77)
      (Deflate.Training.raw ts)
  else
    let some std := Brotli.standard | throw <| IO.userError "standard tables"
    for path in args do Coverage.corpus std path
