import RCompress.Formats.Container.ChannelCuts

open RCompress RCompress.Container Experiments.Box
namespace NKeepStudy

def cases : List (String × List Piece) :=
  let bytes := Experiments.Interrupt.five
  let mid := data .middle [] (.keep 0)
  let start := data .first (bytes.take 10) (.br 2)
  let last := data .last (bytes.drop 10) (.keep 3)
  let tail := data .whole (bytes.drop 10) (.keep 3)
  let split := data .whole (bytes.take 10) (.br 2)
  [("raw",[Store.piece [1,2,3],.padding 0,Store.piece [42]]),
   ("adjacent",[start,last]),("many",[start,.padding 7,mid,.padding 0,.padding 9,last]),
   ("siblings",[split,.padding 0,tail]),("unclosed",[split]),("no-channel",[tail]),
   ("mixed",annotated Access.Examples.key)]

def test (std : Brotli.Standard) (name : String) (ps : List Piece) (k : Nat) : IO Unit := do
  let p : Policy := {key := some Access.Examples.key}
  let rows := Builder.rows ps
  let ref := Transport.finish p std k rows
  let h : Located := ⟨100,Chunk.make (.directory ⟨0,[]⟩)⟩
  let f : Located := ⟨200,Chunk.make (.footer ⟨0,100⟩)⟩
  let mut blocked := 0
  let mut successes := 0
  let mut indirect := 0
  for i in [:rows.length+1] do
    let (xs,ys) := rows.splitAt i
    let answer := Transport.finish p std k (xs++h::(ys++[f]))
    let keep := Transport.barrier ys
    unless answer == (if keep then none else ref) do throw <| IO.userError "gap"
    if keep then
      blocked := blocked+1
      if (ys.head?.map Located.isPad).getD false then indirect := indirect+1
    if answer.isSome then successes := successes+1
    for w in [1,29,16400] do
      let g := Transport.shift i w
      let items := xs.map (Transport.located g) ++ h::(ys.map (Transport.located g)++[f])
      unless Transport.finish p std k items == answer.map (Transport.publish g) do
        throw <| IO.userError "transported gap"
  IO.println s!"{name},{k},{ref.isSome},{rows.length+1},{blocked},{indirect},{successes}"

end NKeepStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "case,credit,original,cuts,blocked,after_padding,successes"
  for (name,ps) in NKeepStudy.cases do
    for k in [0,4,5,512] do NKeepStudy.test std name ps k
