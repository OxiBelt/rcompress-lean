import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Brotli.Segmentation.PreparedCopy

namespace Experiments.MGIssueStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let t := Shared.Search.Length.Saturated.dict s
  let d : Sources := ⟨#[5,6,7,8,9],[s.dict,t],some #[1,0,2]⟩
  let pages := Shelf.prepare .compact 8 d
  let r := Shelf.read .compact pages d.contexts
  IO.println "history,window,checks,local,prefix,static,failed"
  for size in [0,3,8,16] do
    let h : History := {bytes := ((List.range size).map UInt8.ofNat).toArray}
    for w in [1,5,16] do
      let e : Environment := ⟨s.context,d,w,false⟩
      let u := h.available w
      let b := u+d.lz.size
      let mut cases := 0
      let mut loc := 0
      let mut pre := 0
      let mut found := 0
      for n in [2,3,4,5,12,24,25,31,32] do
        for ctx in [:4] do
          for i in [0,1,u,u+1,b,b+1,b+8,b+9,b+t.capacity n,b+s.dict.capacity n+1,
              b+s.dict.capacity n+t.capacity n+1] do
            let v : Reference := ⟨16,i,n,ctx⟩
            for k in [0,n-1,n,64] do
              let ans := Tile.Resolver.transfer r e h v k
              unless ans == copy e h v k do throw <| IO.userError "history"
              if ans.isSome then
                if i ≤ u then loc := loc+1
                else if i ≤ b then pre := pre+1
                else found := found+1
              cases := cases+1
      IO.println s!"{size},{w},{cases},{loc},{pre},{found},{cases-loc-pre-found}"

end Experiments.MGIssueStudy
