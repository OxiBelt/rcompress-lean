import RCompress.Formats.Brotli.Snapshots.SinglePass

namespace Experiments.MKOnceStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  IO.println "stamps,cap,patterns,cuts,success,refused,comparisons"
  for n in [0,1,8,32,64] do
    for k in [0,1,3,4,8,16] do
      let mut good := 0
      let mut breaks := 0
      let mut comparisons := 0
      for a in [:24] do
        let xs := (List.range n).map fun i => UInt64.ofNat ((a*i+(3*i*i))%(a+1))
        let out := Online.build k xs
        for cut in [:n+1] do
          let first := Online.build k (xs.take cut)
          let resumed := first.bind (fun buf => feed k buf (xs.drop cut))
          unless resumed == out do throw <| IO.userError "resume"
          breaks := breaks+1
        if let some b := out then
          let ref := xs.eraseDups
          unless b.table.toList == ref && b.stream.toList == Palette.ranks ref xs &&
              b.comparisons ≤ n*k do throw <| IO.userError "result"
          good := good+1
          comparisons := comparisons+b.comparisons
      IO.println s!"{n},{k},24,{breaks},{good},{24-good},{comparisons}"

end Experiments.MKOnceStudy
