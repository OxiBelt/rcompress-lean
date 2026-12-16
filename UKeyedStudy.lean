import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredProjection

open RCompress LZ Wave Wave.Joint Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "case,cap,entries,live_keys,peak,bytes_if_packed"
  let data := [Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 16).map fun i => UInt8.ofNat ((i*i+i/7)%2)]
  for (v,id) in data.zipIdx do
    for cap in [0,1,2,3,4,8] do
      let q := Search.Wire.fresh ⟨v,17,3,8,cap⟩
      let g := (Deferred.machine q).tariff
      let tab := Grouped.table (Deferred.address cap) 8 g q.task.work.restricted 8 cap v.length
      let mut count := 0
      let mut peak := 0
      let mut unique : Std.HashSet UInt64 := ∅
      for xs in tab do
        let mut keys : Std.HashSet UInt64 := ∅
        for x in xs do
          let k := Deferred.address cap x.code.state
          unless k.toNat < 2^56 && Deferred.rebuild cap k == x.code.state.openFees do
            throw <| IO.userError "inverse"
          count := count+1
          unique := unique.insert k
          keys := keys.insert k
        peak := max peak keys.size
      IO.println s!"{id},{cap},{count},{unique.size},{peak},{7*count}"
