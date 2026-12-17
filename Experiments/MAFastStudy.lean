import RCompress.Formats.Shared.Search.Trade.ReducedFamilies

namespace Experiments.MAFastStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "families,classSize,repeated,assignments,binaryFamilies,population,retained"
  let fs : List Family := [.moving true,.moving false,.fixed .identity,.fixed (.omitLast 1)]
  for n in [1,2,8,24,48] do
    for mix in [0,1,2] do
      let js := fs.zipIdx.flatMap fun (f,i) =>
        (List.range n).map fun j =>
          Job.mk ⟨[UInt8.ofNat (n*i+j)],f,[]⟩ (consecutive (if j == 0 && i < mix then 4 else 1))
      let xs := (List.range (4*n)).map fun i => [UInt8.ofNat i,97,98,99,100]
      for w in [2,16,128] do
        let fast := (compressed w 4 xs js).solve
        let vals := fast.map Point.bill
        let plain := (Trade.frontier (model w 4 xs) js).map Point.bill
        unless vals.length == plain.length && vals.all plain.contains do
          throw <| IO.userError "reduction"
        IO.println s!"4,{n},{mix},{3^js.length},{4-mix},{w},{fast.length}"

end Experiments.MAFastStudy
