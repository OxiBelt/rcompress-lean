import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Segmentation.CompleteTable

namespace Experiments.MGBitsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let t := Shared.Search.Length.Saturated.dict s
  let z := {d with transforms := #[]}
  let lists := [[],[d],[d,t,z,d,t],[z,z],[t,d,z,t,d,t]]
  IO.println "source,limit,cases,success,badContext"
  for (ds,j) in lists.zipIdx do
    for limit in [0,2,8,64] do
      let mut cases := 0
      let mut success := 0
      let mut bad := 0
      for c in [none,some #[],some #[2,0,1,4,5,3,64]] do
        let src : Sources := { staticLists := ds, contexts := c }
        let ps := Shelf.prepare .compact limit src
        for ctx in [:9] do
          let ordered := src.order ctx
          if ordered.isNone then bad := bad+1
          for n in [3,4,7,24,25,31,32] do
            let mut start := 0
            for current in ordered.getD ds ++ [z] do
              let size := current.capacity n
              for id in [start-1,start,start+1,start+size/2,start+size-1,start+size] do
                let reply := Shelf.read .compact ps c ctx n id
                unless reply == ordered.bind (fun a => lookup n a id) do
                  throw <| IO.userError "shelf"
                cases := cases+1
                if reply.isSome then success := success+1
              start := start+size
      IO.println s!"{j},{limit},{cases},{success},{bad}"

end Experiments.MGBitsStudy
