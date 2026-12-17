import RCompress.Algorithms.Reservation.RepriceCredit
import RCompress.Spec.EchoCut

namespace Experiments.OBLimitsStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "prior,wire,settings,projections,changed,menus,agreements"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for n in [2,3,7,15,31,127,129,255,257,1008,4096] do
    let a := Echo.begin ⟨16,false⟩ (List.replicate n 90)
    let b := Echo.again n
    let parts := [a.take 2,a.drop 2,[],b]
    let mut count := 0
    let mut diffs := 0
    let mut menus := 0
    let mut checks := 0
    let base := Growth.Study.log ⟨.powers,n+n⟩ std.context src false parts
    unless Growth.count ⟨.powers,n+n⟩ std.context src false parts == some (n+n) do
      throw <| IO.userError "seed"
    for k in [n+n,n+n+1,n*5,65520,1100000] do
      let predicted := Growth.Study.choose k base
      menus := menus+1
      for p in policies do
        let alt : Settings := ⟨p,k⟩
        let actualRows := Growth.Study.log alt std.context src false parts
        unless applyPolicy alt base == actualRows && Growth.Study.forecast alt base == aggregate actualRows do
          throw <| IO.userError "credit"
        if actualRows != base then diffs := diffs+1
        count := count+1
        unless predicted == Growth.Study.choose k actualRows do throw <| IO.userError "front"
        checks := checks+1
    IO.println s!"{n},{a.length+b.length},5,{count},{diffs},{menus},{checks}"

end Experiments.OBLimitsStudy
