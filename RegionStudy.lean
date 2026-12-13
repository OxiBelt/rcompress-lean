import RCompress.Spec.DelayedStream
import RCompress.Cost.RegionWork
import RCompress.Cost.OnlineProof
import RCompress.Algorithms.RecentPolicy
import RCompress.Algorithms.DirectPackets

open RCompress Wire Brotli Brotli.Encode

namespace RegionStudy
open Encode.Optimal

def fixtures (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let some ts := parseBooks {} Late.library | throw <| IO.userError "books"
  let rates := freeze {} ts
  for k in [0,1,2,3,4,17,257,4096,32759,32760] do
    for b in [false,true] do
      let ps := Late.program b k
      let some resolved := online {} rates {} ps | throw <| IO.userError "missing path"
      let wire := Late.bytes b k
      let n := Late.size k
      unless Packed.write 16 {} n Late.library resolved.packets == wire &&
          (unpack wire)[(Late.shared k).length]? == some b &&
          wire.length == (Late.bitCount b k+7)/8 do throw <| IO.userError "delayed decision"
      IO.FS.writeBinFile (dir / s!"{b}-{k}.br") ⟨wire.toArray⟩
      IO.FS.writeBinFile (dir / s!"{b}-{k}.bin") ⟨(Late.repeated n).toArray⟩
      IO.println s!"{k},{b},{n},{(Late.shared k).length},{wire.length}"

structure Point where
  policy : String
  peak : Nat
  wait : Nat
  slots : Nat
  tests : Nat
  chunks : Nat
  singles : Nat

def dominates (a b : Point) :=
  a.peak ≤ b.peak && a.wait ≤ b.wait && a.slots ≤ b.slots && a.tests ≤ b.tests &&
    (a.peak < b.peak || a.wait < b.wait || a.slots < b.slots || a.tests < b.tests)

def report (key : String) (n : Nat) (ps : List Phrase) : IO Unit := do
  let seed := nearest {} {} ps
  let some initial := train .sweep {} seed | throw <| IO.userError "seed"
  let some batch := usingEngine backward {} initial ps | throw <| IO.userError "batch"
  let some cut := usingEngine regions {} initial ps | throw <| IO.userError "regions"
  unless batch.price 22 n == cut.price 22 n do throw <| IO.userError "changed optimum"
  let same := batch.put 22 n == cut.put 22 n
  let size := batch.bytes 22 n
  let m := ps.length
  let mut v := Cache.initial {}
  let mut outstanding := 0
  let mut peak := 0
  let mut wait := 0
  let mut cuts := 0
  let mut solo := 0
  let mut limit := 0
  let mut steps := 0
  let mut extra := 0
  for q in ps do
    steps := steps+(Cache.row v.allowed).selected.length
    extra := extra+surcharge v q
    limit := limit + credit v.base q
    outstanding := outstanding+1
    peak := max peak outstanding
    v := Cache.fast v q
    if v.allowed == Cache.empty then
      if outstanding == 1 then solo := solo+1
      cuts := cuts+1
      outstanding := 0
    unless outstanding + debt v.allowed ≤ limit do throw <| IO.userError "debt"
    wait := wait + outstanding
  -- At end of input the last packet is no longer waiting.
  wait := wait - outstanding
  if outstanding > 0 then
    if outstanding == 1 then solo := solo+1
    cuts := cuts+1
  let cells := debited (Cache.initial {}) 0 0 ps
  unless cells == 8*m-7*solo && cells ≤ m+7*extra && steps ≤ cells do
    throw <| IO.userError "slot count"
  let options : List Point := [⟨"batch",m,m*(m-1)/2,8*m,0,1,0⟩,
    ⟨"regions",peak,wait,cells,m,cuts,solo⟩]
  for x in options do
    let front := !(options.any (dominates · x))
    IO.println s!"{key},{x.policy},{m},{size},{same},{limit},{x.peak},{x.wait},{x.slots},{x.tests},{x.chunks},{x.singles},{steps},{front}"

def file (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println "file,minimum,depth,policy,phrases,bytes,identicalWire,credit,peak,wait,slots,tests,chunks,singles,steps,frontier"
  for minimum in [3,4] do
    for depth in [1,8,32] do
      let ps := phrases ((greedy 22 minimum 65536 depth).tokens xs)
      report s!"{name},{minimum},{depth}" xs.length ps

end RegionStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => RegionStudy.fixtures dir
  | [path] => RegionStudy.file path
  | _ => throw <| IO.userError "RegionStudy --vectors DIR | file"
