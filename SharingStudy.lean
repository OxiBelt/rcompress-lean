import RCompress.Cost.SharedCounts
import RCompress.Algorithms.SharedNoCut

open RCompress LZ Deflate

namespace SharingStudy

def options := [Training.greedy 65536 16,Training.shortest 65536 16]

def read (path : String) : IO Bytes := do return (← IO.FS.readBinFile path).toList

def report (label : String) (v : Bind.View) (check : Bytes) : IO Unit := do
  let ts := v.tokens
  let i := Credit.stop limits ts
  let some (pre,tail) := Refresh.stage v.history ts | throw <| IO.userError "stage"
  let mut heads := options.map fun source => source.tokens [] pre
  if i > 0 then heads := Cache.opened v.history.toArray ts i :: heads
  let state := Cache.stats tail
  let mut generated := 0
  let mut winner := if i == 0 then v.raw.length else 2^60
  for head in heads do
    let b := Cache.fastOffer state head
    let f := Cache.fixedBytes (Cache.extend state head)
    let d := Cache.dynamicBytes (Cache.extend state head)
    let full := head++tail
    unless d == (Training.raw full).length && f == (Packed.block 64 full).length &&
        Cache.Pick.write tail b == Detach.emit full &&
        b.bytes == min f d do throw <| IO.userError "prices"
    generated := generated+d+(if f ≤ d then f else 0)
    winner := min winner b.bytes
  let best := Cache.choose options v
  unless best.length == winner && best == Refresh.pick options v &&
      Repack.gFrame v.info best == check do throw <| IO.userError "reference"
  let old := Cache.fullCount heads tail
  let now := Cache.sharedCount heads tail
  unless old == now+(heads.length-1)*tail.length && generated ≥ winner do
    throw <| IO.userError "account"
  IO.println s!"{label},{v.info.length},{ts.length},{i},{tail.length},{heads.length},{old},{now},{old-now},{generated},{winner},{generated-winner}"
  (← IO.getStdout).flush

def sample (n : Nat) := (List.range n).map fun i => UInt8.ofNat (i*13+i*i/11+4)

def small (cases : Nat) : IO Unit := do
  let mut count := 0
  let mut queries := 0
  let mut omitted := 0
  for k in [:cases] do
    let h := sample (k+5)
    let ts := List.replicate k (Token.lit 43) ++ [.copy (k+4) (k+3),.copy 2 9,.lit 0]
    for parse in [ts,ts.drop 1,ts.map (fun _ => Token.lit 121)] do
      let some xs := LZ.decode limits h parse | throw <| IO.userError "model"
      let body := Packed.block 64 parse
      let wire := Zlib.wrap (some h) 2 xs body
      let some view := Bind.read (some h) 8 xs.length wire | throw <| IO.userError "view"
      for cut in [:parse.length+1] do
        let b := Cache.fastOffer (Cache.stats (parse.drop cut)) (parse.take cut)
        let result := Cache.Pick.write (parse.drop cut) b
        unless result == Detach.emit parse && result.length == b.bytes do
          throw <| IO.userError "split"
        count := count+1
      let a := Training.greedy 16 1
      let b := Training.shortest 16 1
      for parsers in [[],[a],[b],[a,a],[a,b],[b,a]] do
        let fast := Cache.choose parsers view
        unless fast == Refresh.pick parsers view && fast == Cache.dispatch parsers view do
          throw <| IO.userError "ties"
        queries := queries+1
        if Credit.stop limits view.tokens == 0 then omitted := omitted+parsers.length
  IO.println s!"{count} split prices, {queries} menu comparisons, {omitted} empty parser calls avoided"

end SharingStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then SharingStudy.small 9
  else if args == ["--quick"] then SharingStudy.small 1 else
    IO.println "case,message,tokens,cut,tail,alternatives,individual,shared,saved,trial_bytes,selected,discarded_bytes"
    for path in args do
      let file := System.FilePath.mk path
      let key := file.withExtension ""
      let name := key.fileName.getD "missing"
      let wire ← SharingStudy.read path
      let dict ← SharingStudy.read (key.toString++".dict")
      let check ← SharingStudy.read (".research-cache/refresh-corpus/"++name++".gz")
      let some v := Bind.read (some dict) 8 1100000 wire | throw <| IO.userError name
      SharingStudy.report name v check
