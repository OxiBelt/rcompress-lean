import RCompress.Formats.Shared.Search.GatedPlan

namespace Experiments.LXGateStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  IO.println "action,base,forms,constant,queries,accepted"
  let ts : List Action := [.identity,.omitFirst 9,.omitLast 6,.first .ferment,.all (.shift 32768)]
  for (a,id) in ts.zipIdx do
    let c := classify ⟨[1,2],a,[255]⟩
    let j := Job.mk c.1 [(c.2,3),(c.2,1)]
    for n in [4:32] do
      let b : Bank := ⟨16,fun i => List.replicate n (UInt8.ofNat (i+97))⟩
      let mut count := 0
      let mut fixed := 0
      let mut accepted := 0
      for side in [Side.words,.transforms] do
        let rule := fun (_ : Nat) (_ : Job) => side
        let page := preparePage b n j rule
        let prior := j.prepare b rule
        if let .constant .. := page then fixed := fixed+1
        let out := (c.1.atParam c.2).run (b.word 12)
        for target in [out,out.reverse,out.dropLast,out++[255],[1,2,255],[]] do
          let r := page.ask target.length target
          unless r == prior.query target do throw <| IO.userError "gate"
          count := count+1
          if r.isSome then accepted := accepted+1
      IO.println s!"{id},{n},2,{fixed},{count},{accepted}"

end Experiments.LXGateStudy
