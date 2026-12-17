import RCompress.Formats.Shared.Masks.MaxArray

namespace Experiments.MHIndexStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  IO.println "slots,requests,checked,used,peak,sum"
  for count in [0,1,2,32,63,64,65] do
    for n in [0,1,3,64,256,4096] do
      let xs := (List.range n).map fun k => Need.mk ((73*k+5)%67) ((k*1033)%32769)
      let a := capacities count xs
      let pre := capacities count (xs.take (n/2))
      unless a == capacities count xs.reverse && a == insertAll pre (xs.drop (n/2)) &&
          a.size == count do throw <| IO.userError "prefix"
      for i in [:count] do
        let direct := ((xs.filter fun x => x.key == i).map Need.limit).foldl max 0
        unless a[i]? == some direct && demand xs i == direct do throw <| IO.userError "cap"
      IO.println s!"{count},{n},{count},{(a.filter (· > 0)).size},{a.foldl max 0},{a.foldl (·+·) 0}"

end Experiments.MHIndexStudy
