import RCompress.Cost.RecentTrace
import RCompress.Formats.Zstd.Dict.EchoHash
open RCompress Zstd Zstd.XXH Zstd.XXH.Periodic PhaseCache LZ.Exchange

namespace StripeStudy

/-- Work backwards over legal cache subsets. Every submask of the old
    contents plus the current phase is an allowed successor. -/
def offline (p k n : Nat) : Nat := Id.run do
  let masks := (List.range (2^p)).filter fun m =>
    ((List.range p).filter m.testBit).length ≤ k
  let mut next := Array.replicate (2^p) 0
  for t in [:n] do
    let bit := 1 <<< ((n-1-t)%p)
    let mut now := Array.replicate (2^p) 0
    for m in masks do
      let available := m ||| bit
      let mut best := 0
      for other in masks do
        if (other &&& available) == other then
          best := max best next[other]!
      now := now.set! m (best + if (m &&& bit) == 0 then 0 else 1)
    next := now
  return next[0]!

def data (length salt : Nat) :=
  ((List.range length).map fun i => UInt8.ofNat (i*i+31*i+17+salt*(11*i+3))).toArray

def expand (a : Array UInt8) (d n : Nat) : Bytes := Id.run do
  let mut buf := a
  for _ in [:n] do buf := buf.push buf[buf.size-d]!
  return (buf.extract a.size buf.size).toList

def oracle : IO Unit := do
  let mut plans := 0
  let mut samples := 0
  let mut gaps := 0
  for p in [1:8] do
    for k in [:p+3] do
      for n in [:3*p+4] do
        let answer := offline p k n
        let pins := reserve p k n
        unless answer == benefit p k n && answer == hits (pin pins) p 0 n &&
            loads p pins n + answer == n do
          throw <| IO.userError s!"offline {p} {k} {n}"
        if k < p then
          unless hits (recent p k) p 0 n == 0 do throw <| IO.userError "recent"
          if answer > 0 then gaps := gaps+1
        plans := plans+1
  for d in [1:84] do
    let a := data (d+7) (d%13)
    let p := quota d 8
    let starts := (List.range p).map fun i => (8*i)%d
    unless starts.eraseDups.length == p && (8*p)%d == 0 do throw <| IO.userError "cycle"
    for n in [:98] do
      let xs := expand a d n
      let ref := XXH.hash xs
      for k in [:min p (n/8)+3] do
        let b := budget d n k
        unless fast a d n b == ref && evaluate a d n b == ref &&
            sourceBytes a d n b + 8*benefit p k (n/8) == n do
          throw <| IO.userError s!"hash {d} {n} {k}"
        samples := samples+1
  IO.println s!"{plans} offline traces, {gaps} strict gains over LRU, {samples} short hashes"

def fixtures (dir : System.FilePath) : IO Unit := do
  for (id,bytes,d,n) in [(1,8,1,3),(255,9,9,10),(256,16,16,17),(43013,256,17,131072),
      (65535,2048,2048,4097),(65536,257,257,257),(4294967295,8,8,258),
      (43013,131073,131073,64)] do
    let a := ((List.range bytes).map fun i => UInt8.ofNat (i*31+11)).toArray
    let expected := (← IO.FS.readBinFile (dir / s!"copy-{id}-{bytes}-true.zst")).toList
    for k in [0,1,2,3,16,17,128,32768] do
      unless Dict.Echo.checked id d n a k == some expected do
        throw <| IO.userError s!"frame {id} {d} {n} {k}"
  for (id,d,n,size) in [(0,1,3,8),(2^32,1,3,8),(1,0,3,8),(1,9,3,8),(1,1,2,8),
      (1,1,131073,8),(1,1,3,7)] do
    unless (Dict.Echo.checked id d n (data size 0) 4).isNone do throw <| IO.userError "guard"
  IO.println "64 frame comparisons, 7 refusals"

def frontier : IO Unit := do
  IO.println "length,distance,period,slots,table_bytes,word_probes,source_bytes,lookup_hits,tail_bytes"
  for (n,d) in [(7,3),(31,8),(32,9),(63,2),(64,8),(127,13),(255,256),
      (4097,257),(131071,24),(131072,17),(131072,64),(131072,131073)] do
    let a := data (max d 8) 19
    let p := quota d 8
    let m := n/8
    let ref := XXH.hash (expand a d n)
    let mut prev := n+1
    for k in [:need p m+1] do
      let reads := sourceBytes a d n k
      let net := benefit p k m
      unless reads + 8*net == n && reads < prev && fast a d n k == ref do
        throw <| IO.userError "bad frontier"
      prev := reads
      IO.println s!"{n},{d},{p},{k},{8*k},{m},{reads},{net+k},{n%8}"

end StripeStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => StripeStudy.oracle
  | ["--frames",dir] => StripeStudy.fixtures dir
  | ["--frontier"] => StripeStudy.frontier
  | _ => throw <| IO.userError "StripeStudy --oracle | --frames DIR | --frontier"
