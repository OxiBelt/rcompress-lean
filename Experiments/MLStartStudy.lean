import RCompress.Formats.Brotli.Snapshots.Pages.ScaledStart

namespace Experiments.MLStartStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "length,width,parts,stride,headerBytes,dataBytes,flatHeader,delta"
  for n in [0,1,4,17,31,63,127,256,2048,32768] do
    for u in [1,2,4,5,8,16,32,64] do
      let p := 8*u
      let xs := (List.range n).map fun j => if (j/p)%2 == 1 then 0 else (j*103+17)%16
      let idx := Ends.build u xs
      let ss := Page.slabs p xs
      let mut pos := 0
      for (block,i) in ss.zipIdx do
        unless idx.readHeader i == (pos,block.stride) do throw <| IO.userError "pair"
        pos := pos+block.bytes.size
      let b := idx.index.bytes.size
      unless pos == idx.data.size && b ≤ 3*ss.length do throw <| IO.userError "bytes"
      IO.println s!"{n},{p},{ss.length},{idx.index.stride},{b},{pos},{3*ss.length},{3*ss.length-b}"

end Experiments.MLStartStudy
