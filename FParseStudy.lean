import RCompress.Formats.Deflate.FusedParse

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FParseStudy

def test (h v : Bytes) (id w : Nat) : IO Unit := do
  let mut count := 0
  let mut ties := 0
  let mut issued := 0
  let mut raw := 0
  for c in [1,2,3,4,7,16,32768] do
    let r := Request.full h v 13 w c
    let data := r.solutions .original
    let prices := data.map Solution.price
    let choices := LZ.enumerate limits h v
    let allowed := choices.filter (fun x => Rebase.required x ≤ c)
    let exact := Oracle.pareto (allowed.map fun x =>
      (fixedBits x,(Direct.plan w (Shortcut.program c x)).length))
    unless prices.length == exact.length && prices.all exact.contains do
      throw <| IO.userError "global"
    for how in [Method.original,.span,.token] do
      let found := r.solutions how
      unless found.length == prices.length && (found.map Solution.price).all prices.contains do
        throw <| IO.userError "strategy"
      for x in found do
        unless x.price.1 == fixedBits x.tokens && x.run w c h == some v do
          throw <| IO.userError "valid"
        if !data.contains x then ties := ties+1
        issued := issued+x.price.2
    raw := raw+allowed.length
    count := count+data.length
  IO.println s!"{id},{w},{raw},{count},{ties},{issued}"

end FParseStudy

def main : IO Unit := do
  IO.println "case,width,reference_paths,prices,alternative_ties,all_issues"
  let examples : List (Bytes × Bytes) := [([],[]),([],[144,143,0,255]),
    ([],Joint.Standalone.bytes),([0,0,0],[0,0,0,1,0,0]),([],[5,6,7,5,6,7,5,6]),
    ([],List.replicate 9 65),([1,2,1,2],[1,2,1,2,1,2,1])]
  for ((h,v),id) in examples.zipIdx do
    for w in [1,2,3,4,7,8] do FParseStudy.test h v id w
