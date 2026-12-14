import RCompress.Cost.ForecastCertificate

open RCompress Wire.Observation Zstd Zstd.Compact Zstd.Compact.Challenge
namespace ZMarkStudy

def row (name : String) (x : Witness) : IO Unit := do
  let bs := x.bytes
  let a := bs.toArray
  let orig := amount bs
  let addresses := sites bs
  unless addresses.length == 7 && orig == score x && (Literals.Short.divide bs).isSome do
    throw <| IO.userError "base"
  for i in addresses do
    let mut form := 0
    let mut value := 0
    let mut trusted := 0
    let mut precise := 0
    for b in [:256] do
      let data := a.setIfInBounds i (UInt8.ofNat b)
      let forecast := indexed .firstByte data 2 0 data.size
      let source := Block.mk true 2 data.size data.toList
      let target := patch .firstByte source
      let cutOk := (Literals.Short.divide source.payload).isSome
      unless forecast+target.size == source.size && (forecast == 0) == (target == source) do
        throw <| IO.userError "comparison"
      if (forecast == 0) != (orig == 0) then
        form := form+1
        if cutOk then trusted := trusted+1
      if forecast != orig then
        value := value+1
        if cutOk then precise := precise+1
    IO.println s!"{name},{x.size},{orig},{i},{form},{value},{trusted},{precise}"

end ZMarkStudy

def main : IO Unit := do
  IO.println "case,size,gain,address,decision,amount,decision_cut,amount_cut"
  ZMarkStudy.row "large" large
  ZMarkStudy.row "small" small
