import RCompress.Formats.Brotli.Snapshots.Pages.RowSlices

namespace Experiments.MLBandsStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "width,rows,chunks,partial,values"
  for p in [1,2,3,7,8,16,24,32,64,128,255,256,1024] do
    let mut blocks := 0
    let mut partials := 0
    let mut values := 0
    for n in [:258] do
      let xs := List.range n
      let pages := Page.splitRows p xs
      unless pages.flatten == xs && pages.length == (n+p-1)/p do
        throw <| IO.userError "partition"
      if n%p != 0 then partials := partials+1
      blocks := blocks+pages.length
      let aa := (pages.map List.toArray).toArray
      for i in [:n+2] do
        unless (aa[i/p]?.bind (fun row => row[i%p]?)) == xs[i]? do
          throw <| IO.userError "address"
        values := values+1
    IO.println s!"{p},258,{blocks},{partials},{values}"

end Experiments.MLBandsStudy
