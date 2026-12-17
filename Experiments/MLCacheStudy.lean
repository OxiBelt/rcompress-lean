import RCompress.Formats.Brotli.Snapshots.Pages.FrequencyFailure
import RCompress.Formats.Brotli.Snapshots.Pages.PreferredStorage

namespace Experiments.MLCacheStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "length,pattern,distinct,cap,raw,bytes,checked"
  for n in [0,1,8,17,18,31,64,128,512] do
    for (vs,j) in [List.replicate n (255 : UInt64),
        (List.range n).map (fun i => UInt64.ofNat (i*101+1)),
        (List.range n).map (fun i => UInt64.ofNat ((i/64)%4+1)),
        Page.Failure.cluster n].zipIdx do
      for k in [0,1,4,16,64] do
        let cache := Page.create k Page.pageWidths vs
        let ref := vs.toArray
        unless cache.bytes ≤ 8*vs.length do throw <| IO.userError "size"
        for i in [:vs.length+2] do
          unless cache.get i == ref[i]? do throw <| IO.userError "lookup"
        IO.println s!"{vs.length},{j},{vs.eraseDups.length},{k},{8*vs.length},{cache.bytes},{vs.length+2}"

end Experiments.MLCacheStudy
