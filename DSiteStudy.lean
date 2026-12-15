import RCompress.Formats.Deflate.DonorFlanks

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse

namespace DSiteStudy
open Flank

def signature (xs : List Nat) :=
  let bs := batches xs
  ((Joint.group bs 0).map Batch.size, [stats bs 1,stats bs 2,stats bs 3])

def trial (n : Nat) (sources : List (List Nat)) : IO Unit := do
  let mut sites := 0
  let mut kept := 0
  let mut wrong := 0
  for xs in sources do
    let atlas := table xs
    for suffix in [[],[1],[2,2],[1,1,2,1]] do
      let actual := table (xs++suffix)
      for v in [0,1,2,3] do
        let mut known := []
        let mut outdated := []
        let mut bad := false
        for i in [:xs.length] do
          sites := sites+1
          unless query atlas suffix i == actual[i]? do throw <| IO.userError "suffix"
          let ready := key atlas suffix i v
          let stale := key atlas [] i v
          let shape := signature ((xs++suffix).set i v)
          if let some old := known.lookup ready then
            unless old == shape do throw <| IO.userError "identity"
          else
            known := (ready,shape)::known
          if let some old := outdated.lookup stale then
            if old != shape then bad := true
          else
            outdated := (stale,shape)::outdated
        kept := kept+known.length
        if bad then
          wrong := wrong+1
  IO.println s!"{n},{sources.length},{sites},{kept},{wrong}"

end DSiteStudy

def main : IO Unit := do
  IO.println "length,inputs,sites,kept,stale_collisions"
  for n in [1:10] do
    let xs := (List.range (2^n)).map fun i =>
      (List.range n).map fun k => if i.testBit k then 1 else 2
    DSiteStudy.trial n xs
  for n in [16,32,64,128,285] do
    DSiteStudy.trial n [List.replicate n 1,List.replicate n 2]
