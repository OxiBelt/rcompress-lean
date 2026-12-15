import RCompress.Formats.Container.DirectoryFeed

open RCompress RCompress.Container RCompress.Container.Stream Wire

namespace QDirStudy

def trial (n : Nat) : IO Unit := do
  let es := (List.range n).map fun j =>
    Entry.mk (5+125*j) (List.replicate (j%9) (UInt8.ofNat j))
  let d := Directory.mk (if n == 0 then 0 else 127+n) es
  let slow := Pad.field 9 d.repeated ++ es.flatMap fun e =>
    Pad.field 9 e.ptr ++ Pad.field 9 e.head.length ++ e.head
  let mut tested := 0
  let mut accepted := 0
  let mut cases := 0
  for k in [0,1,n/2,n].eraseDups do
    let q := Debt.prior (es.take k).reverse
    for raw in [d.put,slow,d.put.dropLast,slow++[128],d.put++[0,0],
        d.put.modify 0 (· ^^^ 1),slow.modify (slow.length/2) (· ^^^ 8),[]] do
      let ref := (Directory.parse raw).bind fun ds => Match.alive (q.announce 51 ds)
      unless Match.directory q 51 (raw.map fun b => [b]) == ref &&
          (Match.directory (.due 1 2 es) 51 [raw]).isNone &&
          (Match.directory .mismatch 51 [raw]).isNone do
        throw <| IO.userError "directory"
      if ref.isSome then accepted := accepted+1
      let ids := if n ≤ 8 then List.range (raw.length+1)
        else [0,1,8,9,10,raw.length/2,raw.length-1,raw.length]
      for cut in ids do
        unless Match.directory q 51 [[],raw.take cut,[],raw.drop cut] == ref do
          throw <| IO.userError "split"
        tested := tested+1
      cases := cases+1
  IO.println s!"{n},{d.put.length},{slow.length},{cases},{accepted},{tested}"

end QDirStudy

def main : IO Unit := do
  IO.println "rows,canonical_bytes,wide_bytes,streams,accepted,packet_splits"
  for n in [0,1,2,4,8,16,32,64,128,256] do QDirStudy.trial n
