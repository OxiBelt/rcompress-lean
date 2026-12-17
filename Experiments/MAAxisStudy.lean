import RCompress.Formats.Shared.Search.Trade.DirectoryCost

namespace Experiments.MAAxisStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let cs := (List.range 64).map fun i => (⟨i/16,i/4%4,i%4⟩ : Trade.Bill)
  IO.println "offset,pairs,better,equal,worse,incomparable"
  for w in [0,1,64,32768] do
    let bump : Trade.Bill := ⟨w,w*2,w*256⟩
    let mut better := 0
    let mut equal := 0
    let mut worse := 0
    let mut mixed := 0
    for a in cs do
      for b in cs do
        unless decide (a.Fits b) == decide ((a.add bump).Fits (b.add bump)) do
          throw <| IO.userError "cancellation"
        if a == b then equal := equal+1
        else if a.Fits b then better := better+1
        else if b.Fits a then worse := worse+1
        else mixed := mixed+1
    IO.println s!"{w},{cs.length^2},{better},{equal},{worse},{mixed}"

end Experiments.MAAxisStudy
