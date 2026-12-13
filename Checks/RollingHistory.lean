import Checks.Common

namespace Checks
open RCompress LZ Brotli Brotli.Rolling

def rollingHistory : IO Unit := do
  let some std := standard | throw <| IO.userError "standard"
  let src := { ordinary std with lz := #[88,89,90] }
  for w in [2,8,1008,65520,2^62-16] do
    let env : Environment := ⟨std.context,src,w,true⟩
    let mut h : History := {}
    let mut b : Bank := {}
    let mut sent : Bytes := []
    for i in [:48] do
      let lits := List.replicate (i%5) (UInt8.ofNat (65+i))
      let avail := min w (h.bytes.size+lits.length)
      let d := avail+i%4
      let d := max 1 d
      let op : Instruction := ⟨lits,some ⟨17,d,2+i,0⟩,{}⟩
      let some effect := Resume.prepare env b.size 100 op | throw <| IO.userError "prepare"
      let some full := issue env h 100 op | throw <| IO.userError "issue"
      let base := b.add lits
      let source := Rolling.generate env base effect
      let (output,off) := source.deliver 0 [0,1,4,0,2,9,41]
      verify "available bytes" (off == 2+i && output.length == off)
      b := base.commit env effect
      h := full
      verify "after effect" (b.recover sent == h && b.prior 1 == h.prior 1 &&
        b.prior 2 == h.prior 2 && b.tape.out.toList == base.tape.out.toList++output)
      if i%3 != 0 then
        sent := sent ++ b.tape.out.toList
        b := b.emit w
        verify "growth" (b.recover sent == h && b.tape.base.cells.size == min h.bytes.size w &&
          b.tape.out.size == 0)
  let x := (List.range 7).map UInt8.ofNat
  for k in [1,2,7] do
    let a := x.take k
    let z := List.replicate k (42 : UInt8)
    let h := a ++ Eviction.suffix k
    let got := Link.result Eviction.win z.toArray h k (2*k)
    verify "future discarded" (retain 1008 (h++z) == Eviction.suffix k++z &&
      got == h++z++a)
  let requests := [Token.lit 14, .copy 1 9, .copy 4 17, .copy 8 24, .copy 7 6, .copy 4 11,
    .copy 3 7, .copy 32 33, .lit 53, .copy 31 18]
  for w in [0,1,7,8,9,31,32,33,65536] do
    let p := Limits.mk w 2 64
    for h in [[],[1,2,3],(List.range 70).map UInt8.ofNat] do
      for tail in [[],[Token.copy 0 2],[.copy 1 0],[.copy 1 65],[.copy (w+1) 2]] do
        let ts := requests.filter (fun x => match x with
          | .copy d _ => d ≤ w
          | .lit _ => true) ++ tail
        let run := Rotate.replay p h ts
        verify "rotating replay" (run.map (fun z => z.1.toList) == LZ.decode p h ts)
        if let some (output,ring) := run then
          verify "end window" (ring.retained == retain w (h ++ output.toList))
  IO.println "shared dictionary spill, cyclic reads, empty quotas and 62-bit sparse history passed"

end Checks
