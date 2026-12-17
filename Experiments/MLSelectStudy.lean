import RCompress.Formats.Brotli.Snapshots.Pages.ChosenLayout

namespace Experiments.MLSelectStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "set,values,orders,queries,choices,plain,best,worst"
  for (k,j) in [0,1,2,3,5,7,16,31,64,129,256].zipIdx do
    let vs := (List.range (3*k)).map fun i => UInt64.ofNat ((i%k)*307+4)
    let base := vs.eraseDups
    let mut queries := 0
    let mut selected := 0
    let mut best := 65536
    let mut worst := 0
    let mut plain := 0
    for o in Page.menu do
      let book := rearrange vs base o
      for p in [0,1,8,16,31,64,128,1024] do
        let some a := Page.realize p book vs | throw <| IO.userError "layout"
        unless a.bytes == Page.fee p (Palette.ranks book vs) +
            Page.charge (book.map UInt64.toNat) do throw <| IO.userError "price"
        let ref := vs.toArray
        for i in [:vs.length+1] do
          unless a.load i == ref[i]? do throw <| IO.userError "cell"
          queries := queries+1
        best := min best a.bytes
        worst := max worst a.bytes
        selected := selected+1
        if p == 0 then plain := a.bytes
    IO.println s!"{j},{vs.length},3,{queries},{selected},{plain},{best},{worst}"

end Experiments.MLSelectStudy
