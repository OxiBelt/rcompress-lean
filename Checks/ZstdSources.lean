import Checks.Common

namespace Checks
open RCompress Zstd LZ

def sourceChecksZstd : IO Unit := do
  let mut cases := 0
  let mut across := 0
  let mut probes := 0
  for w in [0,1,2,3,4,7,8,11,16] do
    for mode in [WindowRule.rfc,.inclusive] do
      for dict in [[],[222],(List.range 17).map fun i => UInt8.ofNat (121+i)] do
        let src : SplitReplay.Sources := ⟨w,dict.toArray,mode⟩
        let cap := src.ceiling
        let mut old : Bytes := []
        let mut ring := Ring.create 0
        for n in [0,1,w-1,1,3,7,2,21] do
          let slice := (List.range n).map fun i => UInt8.ofNat (i + old.length)
          old := old++slice
          let bulk := ring.bulk cap slice.toArray
          verify "bulk complete state" (bulk == ring.grow cap slice.toArray)
          ring := bulk
          verify "logical occupancy" (ring.cells.size == min cap old.length &&
            ring.retained == retain cap old)
          for d in [1:min old.length (src.ctx.reach old.length)+1] do
            verify "distinguishing suffix" (src.ctx.observe old d == old[old.length-d]?)
            probes := probes+1
          for d in [1:old.length+dict.length+4] do
            for extra in [0,2] do
              let pool : Bytes := [43,81,53]
              let ncopy := d+5
              let qs : List Sequence := [⟨extra,d+3,ncopy⟩]
              let limit := pool.length + ncopy
              let trial := SplitReplay.loop src initial ⟨ring,#[]⟩ old.length pool limit qs
              let actual := trial.map fun v => (v.1.out.toList,v.2)
              let want := Zstd.execute src.ctx initial old pool limit qs
              verify "three-source copy" (actual == want)
              if want.isSome then
                let (a,b,c) := SplitReplay.quota old.length extra d ncopy
                verify "traffic" (a+b+c == ncopy)
                if a > 0 && b > 0 && c > 0 then across := across+1
              let short := SplitReplay.loop src initial ⟨ring,#[]⟩ old.length pool (limit-1) qs
              verify "budget" short.isNone
              cases := cases+1
  for cap in [:24] do
    for prior in [:37] do
      let a := (List.range prior).map UInt8.ofNat
      let history := (Ring.create 0).grow cap a.toArray
      for mid in [:10] do
        let b := (List.range mid).map fun i => UInt8.ofNat (i+60)
        let next := history.bulk cap b.toArray
        for n in [0,1,cap/2,cap-1,cap,cap+1] do
          let c := (List.range n).map fun i => UInt8.ofNat (i+120)
          let fast := next.bulk cap c.toArray
          verify "cursor, contents and rotation" (fast == next.grow cap c.toArray &&
            fast.retained == retain cap (a++b++c))
  let c : Context := ⟨3,[9],.rfc⟩
  let inclusive := {c with rule := WindowRule.inclusive}
  verify "dictionary only at equality" (c.observe [1,2,3] 3 == some 1 &&
    (c.probe [1,2,3] 3).isNone && (inclusive.probe [1,2,3] 4).isNone &&
    (c.probe [0,1,2,3] 3).isNone && (inclusive.probe [0,1,2,3] 3).isSome)
  for width in [0,2,3,32,1024,131072,2^30] do
    let xs := (List.range 512).map fun i => UInt8.ofNat i
    let first := (Ring.create 0).grow width xs.toArray
    verify "no speculative allocation" (first.cells.size == min 512 width)
    if width ≥ 2 then
      verify "amortized witness" (Ring.traffic width 0 [width-1,2] == width+1+(width-2))
  let x := (List.range 2051).map fun i => UInt8.ofNat (i*i/7%42)
  let f := Group.frame (Group.withTrees Huffman.Forward.scheme (Group.greedy 128 12)) 97 x
  for win in [131071,131072,httpMax] do
    let p := {http with maxWindow := win}
    for limit in [0,2050,2051,4102] do
      for data in [[],f.take 7,f.dropLast,f,f++f] do
        verify "rolling frame equality" (SplitReplay.decode p limit data == Zstd.decode p limit data)
  IO.println s!"{cases} Zstandard source trials, {across} three-way crossings and {probes} distinguishing probes passed"

end Checks
