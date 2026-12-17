import RCompress.Formats.Shared.Search.DualSearch

namespace Experiments.LWDualStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  let transforms : Array Transform := (List.range 255).toArray.map fun i =>
    if i < 128 then ⟨[60],.all (.shift (i*257)),[62]⟩
    else if i < 192 then ⟨[],.first (.shift (i*251)),[0]⟩
    else if i < 224 then ⟨[60],.omitFirst 7,[62]⟩
    else if i < 240 then ⟨[60],.all .ferment,[62]⟩
    else ⟨[],.identity,[]⟩
  let tasks := jobs transforms
  IO.println "words,classes,wordDriven,rankDriven,positive,perturbed,accepted"
  for n in [1,15,16,17,31,32,64,65,128,129,256] do
    let b : Bank := ⟨n,fun i => [240,1,2,UInt8.ofNat i,97,102,104,UInt8.ofNat (i/2)]⟩
    let a := Shared.Search.plan transforms b fewer
    let left := Shared.Search.plan transforms b fun _ _ => .words
    let right := Shared.Search.plan transforms b fun _ _ => .transforms
    let wc := (tasks.filter fun j => fewer n j == .words).length
    let mut ok := 0
    for r in [:255] do
      let i := (r*31)%n
      let some t := transforms[r]? | throw <| IO.userError "rank"
      let target := t.run (b.word i)
      for y in [target,target.drop 1,target++[62]] do
        let result := Shared.Search.search a y
        unless result == Shared.Search.search left y && result == Shared.Search.search right y do
          throw <| IO.userError "direction"
        if y == target then
          unless result.isSome && result.getD 0 ≤ b.id i r do throw <| IO.userError "lost"
        if result.isSome then ok := ok+1
    IO.println s!"{n},{tasks.length},{wc},{tasks.length-wc},255,510,{ok}"

end Experiments.LWDualStudy
