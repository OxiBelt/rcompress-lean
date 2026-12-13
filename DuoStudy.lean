import RCompress.Algorithms.AdlerBatch
import RCompress.Cost.DemandPairCost
import RCompress.Algorithms.HashGreedy
import RCompress.Formats.Deflate.Tables
open RCompress LZ LZ.Demand

namespace DuoStudy

/-- Independent expanding model with byte-at-a-time overlap. -/
def bytes (h : Bytes) (ts : List Token) : Bytes := Id.run do
  let mut all := h.toArray
  for t in ts do
    match t with
    | .lit b => all := all.push b
    | .copy d n =>
      for _ in [:n] do all := all.push all[all.size-d]!
  return (all.extract h.length all.size).toList

def verify (limits : Limits) (h : Bytes) (ts : List Token) (xs : Bytes) (full : Bool) : IO Unit := do
  let n := xs.length
  let c := CRC.digest4 xs
  let a := Adler.checksum xs
  unless joint limits h n ts == some (n,c,a) do throw <| IO.userError "joint"
  if n > 0 && (joint limits h (n-1) ts).isSome then throw <| IO.userError "quota"
  if full then
    for mode in [Policy.fetch,.serial,.parallel] do
      unless crc mode limits h n ts == some (n,c) do throw <| IO.userError "CRC"
    for recover in [false,true] do
      unless adler recover limits h n ts == some (n,a) do throw <| IO.userError "Adler"

def data (n salt : Nat) := (List.range n).map fun i =>
  UInt8.ofNat (73*i + i*i + salt*31 + i*salt/9)

def oracle : IO Unit := do
  let mut count := 0
  for w in [1,2,3,4,7,16] do
    for length in [1,2,3,4,5,16] do
      for d in [1:w+1] do
        for t in [0,1,2,3,9,20] do
          let h := data (2*w+7) (d+t)
          let ts := (List.range t).map fun i =>
            if i%5 == 4 then Token.lit (UInt8.ofNat i)
            else .copy d (1+(t+i*7)%length)
          verify ⟨w,1,length⟩ h ts (bytes h ts) true
          count := count+1
  for (d,l) in [(1,258),(2,257),(3,256),(4,258),(258,258),(259,258),(32768,258)] do
    let h := data 65539 27
    let ts := (List.replicate 19 (.copy d l)) ++ [.lit 0,.copy 2 7]
    verify Deflate.limits h ts (bytes h ts) true
  for ts in [[Token.copy 0 3],[.copy 1 3],[.lit 0,.copy 2 3],[.lit 0,.copy 1 2],
      [.lit 1,.copy 1 259]] do
    unless (joint Deflate.limits [] 1000 ts).isNone do throw <| IO.userError "invalid"
  IO.println s!"{count} ring traces, 7 long histories, 5 invalid streams"

def report (name : String) (h : Bytes) (ts : List Token) (xs : Bytes) : IO Unit := do
  verify Deflate.limits h ts xs true
  let n := xs.length
  let some (_,s) := prepare Deflate.limits 2 h.length n ts | throw <| IO.userError "narrow"
  let some (_,t) := prepare Deflate.limits 4 h.length n ts | throw <| IO.userError "wide"
  let al := s.plan.length
  let cr := t.plan.length
  unless ts.length ≤ cr && cr ≤ al && al ≤ n do throw <| IO.userError "account"
  IO.println s!"{name},{h.length},{n},{ts.length},{CRC.digest4 xs},{Adler.checksum xs},{cr+al},{al},{al-cr}"
  (← IO.getStdout).flush

end DuoStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then DuoStudy.oracle
  else
    IO.println "input,preset,output,tokens,crc32,adler32,separate_jobs,fused_jobs,extra_crc_updates"
    if args.isEmpty then
      for (l,d) in [(3,4),(4,5),(16,16),(16,17),(258,258),(258,259)] do
        let h := DuoStudy.data d l
        let ts := List.replicate (2*l) (Token.copy d l)
        DuoStudy.report s!"l{l}-d{d}" h ts (DuoStudy.bytes h ts)
    for path in args do
      let xs := (← IO.FS.readBinFile path).toList
      DuoStudy.report ((System.FilePath.mk path).fileName.getD path) []
        (Graph.encode Deflate.limits 65536 16 [] xs) xs
