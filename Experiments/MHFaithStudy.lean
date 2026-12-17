import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Masks.ResolverOrder

namespace Experiments.MHFaithStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let t := Search.Length.Saturated.dict s
  let f := Brotli.Singleton.emptyFile
  let ps := [Page.make .compact 0 d,Page.make .compact 8 t,Page.make .compact 1 d]
  IO.println "contexts,checks,legal,accepted,tight,missing"
  let maps := [none,some #[0],some #[1],some #[2],some #[3],some #[]]
  for (c,i) in maps.zipIdx do
    let src : Sources := ⟨#[],[d,t,d],c⟩
    let installed := Masks.attach .compact src ps
    let mut tests := 0
    let mut legal := 0
    let mut accepted := 0
    let mut tight := 0
    for n in [4,8,12,24] do
      let ids := [0,7,d.capacity n-1,d.capacity n,t.capacity n-1,t.capacity n,
        d.capacity n+t.capacity n,2*d.capacity n+t.capacity n]
      for id in ids do
        let answer := (src.order 0).bind (fun lists => Brotli.lookup n lists id)
        let output := answer.getD [65,66,67,68]
        if output.isEmpty then continue
        let input := Brotli.Singleton.encode f n id output.length
        let ans := installed.inflate s.context true output.length input
        unless ans == Brotli.decode s.context src true output.length input && ans == answer do
          throw <| IO.userError "wire order"
        if answer.isSome then legal := legal+1
        if ans.isSome then accepted := accepted+1
        if (installed.inflate s.context true (output.length-1) input).isNone then tight := tight+1
        tests := tests+1
    IO.println s!"{i},{tests},{legal},{accepted},{tight},{tests-legal}"

end Experiments.MHFaithStudy
