import RCompress.Algorithms.Reservation.GreedyWindows

namespace Experiments.NTWindowStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Regret
open RCompress.LZ.Reservation.Regret.Levels

def run : IO Unit := do
  IO.println "profile,v,depth,online,offline,extraAtLimit,minimaxExcess,offlineExcess,maxReduction,onlineFirst,onlineLastParent"
  for (profile,v) in [("small",256),("deflate",32768),("frame",131072),("http",2^23),
      ("brotli",2^24-16),("large",2^62-16)] do
    let xs := Joint.schedule 2 3 1 v
    let ys := Inverse.Binary.schedule v
    let c := Inverse.Binary.price
    let mut first := 0
    let mut second := 0
    for (signal,zs) in [(true,xs),(false,ys)] do
      let mut pay := 0
      let mut prev := 0
      let mut worst := 0
      for y in zs.reverse do
        pay := pay+y
        worst := max worst (pay-c (prev+1))
        prev := y
      if signal then first := worst else second := worst
    unless xs.sum == doubleBill v && ys.sum == c v && first == v-(v+1).log2 &&
        xs.length == ys.length && first ≤ second && ys.sum ≤ xs.sum do
      throw <| IO.userError "policy"
    IO.println s!"{profile},{v},{xs.length},{xs.sum},{ys.sum},{xs.sum-ys.sum},{first},{second},{second-first},{xs.reverse.headD 0},{top xs.tail}"

end Experiments.NTWindowStudy
