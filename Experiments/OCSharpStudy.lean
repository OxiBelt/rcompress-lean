import RCompress.Algorithms.Reservation.CompactGap

namespace Experiments.OCSharpStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "extra,output,input,strategies,priorRequests,shortRequests,verified"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let w : Window := ⟨10,false⟩
  let xs := List.replicate 1008 (11 : UInt8)
  for extra in [0,1,31,1008,4096,65536,131072,262144] do
    let ys := List.replicate (1008+extra) (17 : UInt8)
    let parts := Trim.sample w xs ys
    let mut valid := 0
    for pol in policies do
      let q : Settings := ⟨pol,2016+extra⟩
      let m := meter q std.context src false parts
      let small := Trim.writes (Growth.begin q std.context src false) parts
      unless m.output == some (xs++ys).toArray &&
          Trim.decode q std.context src false parts == some (xs++ys) &&
          (aggregate m.rows).writes == 2016+extra && small == 2016 do
        throw <| IO.userError "gap"
      valid := valid+1
    IO.println s!"{extra},{2016+extra},{parts.flatten.length},3,{2016+extra},2016,{valid}"

end Experiments.OCSharpStudy
