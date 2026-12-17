import RCompress.Formats.Shared.Search.Share.SharedSavings

namespace Experiments.LYPriceStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let fs : List Family := [.fixed .identity,.fixed (.omitLast 4),.moving true,.moving false]
  IO.println "classes,activeUsers,keysSeparate,keysShared,bytesSeparate,bytesShared,saved"
  for n in [1,2,4,16,63] do
    let js := fs.flatMap fun f => (List.range n).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],f,[]⟩ [(0,i)]
    let b : Bank := ⟨256,fun i => [UInt8.ofNat i,0,127,255]⟩
    for k in [0,1,2,8,63] do
      let p := fun j : Job => if (j.shape.lead.headD 0).toNat < k then
        Share.Path.project else .scan
      let keys := fun f => (b.compile f).size
      let bytes := fun f => footprint (b.compile f)
      let newBytes := reserved 4 p js bytes
      let actual := (fs.map fun f => footprint (shared b 4 f p (members js f))).sum
      let users := (fs.map (clients 4 p js)).sum
      unless actual == newBytes && baseline 4 p js bytes == actual+saved 4 p js bytes &&
        users == 3*min n k do throw <| IO.userError "allocation"
      IO.println s!"{js.length},{users},{baseline 4 p js keys},{reserved 4 p js keys},{baseline 4 p js bytes},{actual},{saved 4 p js bytes}"

end Experiments.LYPriceStudy
