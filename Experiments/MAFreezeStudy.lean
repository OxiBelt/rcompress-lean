import RCompress.Formats.Shared.Search.Trade.FrozenEntry

namespace Experiments.MAFreezeStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

open Shared.Search.Trade.Frozen

def run : IO Unit := do
  let b : Bank := ⟨32,fun i => [241,UInt8.ofNat i,65,65]⟩
  let js := (List.range 15).map fun i =>
    Job.mk ⟨[UInt8.ofNat i],if i%5 == 0 then .fixed (.omitLast 4) else .moving true,[]⟩
      (consecutive (i+1))
  let inputs := js.flatMap fun j =>
    (List.range b.size).map fun i => (j.shape.atParam 0).run (b.word i)
  IO.println "mode,entries,constant,direct,post,project,retainedRankCells,queries"
  for (mode,k) in [Share.Path.scan,.post,.project].zipIdx do
    let sel := fun (_ : Job) => mode
    let pages := Frozen.install b 4 js sel
    let prior := groupPlan b 4 js sel
    let mut constant := 0
    let mut scan := 0
    let mut post := 0
    let mut project := 0
    let mut keys := 0
    for p in pages do
      match p with
      | .constant .. => constant := constant+1
      | .live _ _ _ (.direct ..) => scan := scan+1
      | .live _ _ _ (.indexed (.words _ _ dir)) =>
        post := post+1
        keys := keys+dir.size
      | .live _ _ _ (.indexed (.transforms ..)) => project := project+1
    for x in inputs do
      let newValue := Frozen.evaluate pages x
      unless newValue.isSome && newValue == Share.execute prior x do
        throw <| IO.userError "stage"
    IO.println s!"{k},{pages.length},{constant},{scan},{post},{project},{keys},{inputs.length}"

end Experiments.MAFreezeStudy
