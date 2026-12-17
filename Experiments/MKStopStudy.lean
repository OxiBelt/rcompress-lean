import RCompress.Formats.Brotli.Snapshots.EarlyStop

namespace Experiments.MKStopStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  IO.println "length,cap,patterns,refused,seenBeforeStop,afterStop"
  for n in [0,1,8,17,64,127] do
    for k in [0,1,3,8,16,32,64] do
      let mut refused := 0
      let mut seen := 0
      let mut skipped := 0
      for seed in [:64] do
        let vs := (List.range n).map fun i => UInt64.ofNat ((i*i*seed+7*i)%(seed+1))
        let failed := (Online.build k vs).isNone
        unless failed == (limited k vs).isNone && failed == (k < vs.eraseDups.length) do
          throw <| IO.userError "detection"
        if failed then
          refused := refused+1
          let mut index := 0
          for i in [:n] do
            if (Online.build k (vs.take (i+1))).isNone then
              index := i+1
              break
          unless index > 0 && (vs.take index).eraseDups.length == k+1 &&
              (vs.take (index-1)).eraseDups.length == k do throw <| IO.userError "first"
          seen := seen+index
          skipped := skipped+n-index
      IO.println s!"{n},{k},64,{refused},{seen},{skipped}"

end Experiments.MKStopStudy
