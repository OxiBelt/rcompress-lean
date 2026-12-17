import RCompress.Formats.Brotli.Snapshots.Pages.PageCharge

namespace Experiments.MLPriceStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "kind,length,page,global,paged,savedBits,dirBits,padBefore,padAfter,improved"
  for n in [0,1,7,8,15,16,17,63,64,65,123,256,1024] do
    let full := List.range n
    let tests := [List.replicate n 0,full.map (fun i => i%16),
      full.map (fun i => if i < n-1 then 0 else 15),
      full.map (fun i => if i%13 == 0 then i%16 else 0),
      full.map (fun i => if i%128 < 96 then 0 else (i*i)%16)]
    for (xs,j) in tests.zipIdx do
      for p in [1,3,7,8,11,16,31,32,64,128,256] do
        let some pack := Page.store p xs | throw <| IO.userError "encode"
        let a := (Narrow.compress xs).bytes.size
        let b := pack.bytes
        let gross := Page.saved p xs
        let dir := 8*pack.records.directory.size
        let before := Page.fill xs
        let after := Page.fillTotal p xs
        unless 8*b+gross+before == 8*a+dir+after && (b < a) == (dir+after < gross+before) do
          throw <| IO.userError "account"
        IO.println s!"{j},{n},{p},{a},{b},{gross},{dir},{before},{after},{decide (b < a)}"

end Experiments.MLPriceStudy
