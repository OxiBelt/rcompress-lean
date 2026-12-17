import RCompress.Algorithms.Reservation.PolicyReport
import RCompress.Formats.Brotli.Store

namespace Experiments.OBViewStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "n,stream,recordings,replays,matched,menus,unique,tied"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for n in [1,3,7,11,63,127,253,511] do
    let head := Window.wire ⟨10,false⟩
    let part := fun i =>
      let h := if i == 0 then head else []
      Wire.pack (h ++ rawBlock h.length (List.replicate (n+i) (UInt8.ofNat i)))
    let packets := (List.range 4).map part ++ [Wire.pack Brotli.stop]
    let k := 4*n+6
    let m := meter ⟨.powers,k⟩ std.context src false packets
    let some data := m.output | throw <| IO.userError "baseline"
    unless data.size == k do throw <| IO.userError "length"
    let mut checks := 0
    let mut menus := 0
    let mut ties := 0
    for credit in [k,k*2,1100000] do
      let options := Growth.Study.choose credit m.rows
      if options.length > 1 then ties := ties+1
      menus := menus+1
      for p in policies do
        let q : Settings := ⟨p,credit⟩
        let rerun := meter q std.context src false packets
        unless rerun.output == m.output && applyPolicy q m.rows == rerun.rows &&
            Growth.Study.forecast q m.rows == aggregate rerun.rows &&
            options == Growth.Study.choose credit rerun.rows do throw <| IO.userError "menu"
        checks := checks+1
    IO.println s!"{n},{k},1,{checks},{checks},{menus},{menus-ties},{ties}"

end Experiments.OBViewStudy
