import Checks.Common

namespace Checks
open RCompress

def detector (threshold : Nat) : Cuts.Machine Nat where
  feed s xs := s+xs.length
  hit s := decide (threshold ≤ s)
  append := by intros;simp [Nat.add_assoc]
  stable := by intros;simp_all;omega

def cutSearch : IO Unit := do
  let mut count := 0
  let mut deliveries := 0
  let mut restarted := 0
  for n in [:129] do
    let xs := List.replicate n 0
    let mut worst := 0
    for threshold in [1:n+2] do
      let m := detector threshold
      let answer := m.search 0 xs
      let ref := m.linear 0 xs
      let traffic := m.restartBytes 0 xs 0
      verify "first hit" (answer.index == threshold && ref == answer.index)
      verify "checkpoint charge" (answer.bytes ≤ n && answer.bytes ≤ traffic)
      count := count+1
      deliveries := deliveries + answer.bytes
      restarted := restarted + traffic
      worst := max worst answer.tests
    verify "decision depth" (worst == if n = 0 then 0 else n.log2+1)
  IO.println s!"checked {count} threshold problems, {deliveries} supplied bytes vs {restarted} on restart"

open Brotli Brotli.Resume in
def cutCodec : IO Unit := do
  let some s := standard | throw <| IO.userError "Brotli data"
  let stored := (List.range 72).map UInt8.ofNat
  let cases : List (String × Bytes × Bytes) := [
    ("stored",directStore stored,stored),
    ("literal",Experiments.Interrupt.five,[65,66,65,66,65]),
    ("mixed",[31,17,0,0,164,20,64,114,16,69,144,169,195,115,250,5],"hello hello hello\n".toUTF8.toList),
    ("run",Uniform.Tile.shortest 78 198,List.replicate 198 78)]
  for (label,wire,plain) in cases do
    let n := plain.length
    let start := Resume.start s.context (ordinary s) false
    let mut bytes := 0
    let mut replay := 0
    let mut calls := 0
    for target in [:n+1] do
      let answer := Container.Two.firstCut s wire target n
      let m := sensor n target
      let expected := if target = 0 then 0 else m.linear start wire
      verify "byte cutoff" (answer.index == expected && expected ≤ wire.length)
      let framed := Container.Two.encode s {} wire target n
      verify "encoded earliest" (Container.unpack {} s n framed == some [plain])
      if expected > 0 then
        let premature := Container.Two.divide {} wire (expected-1) target n
        verify "previous cutoff rejected" ((Container.extract {} s (n+100) premature).isNone)
        replay := replay + m.restartBytes start wire 0
      bytes := bytes+answer.bytes
      calls := calls+answer.tests
    IO.println s!"cut {label}, {n+1} targets, {calls} probes, {bytes} bytes vs {replay} on restart"

end Checks
