import Checks.Common

namespace Checks
open RCompress Gzip

def members : IO Unit := do
  verify "sharp member" (smallest.length == 20 && Incremental.decode 0 [smallest] == some [])
  verify "empty wire not a member" ((Incremental.decode 0 [[],[]]).isNone)
  let first := encode [1]
  let second := Deflate.Training.gzip (Deflate.Training.shortest 13 4) [2,2,2,2,2,2,2]
  let input := first ++ smallest ++ second
  let expected : Bytes := [1,2,2,2,2,2,2,2]
  let mut count := 0
  for i in [:input.length+1] do
    let rest := input.drop i
    for j in [:rest.length+1] do
      let chunks := [input.take i,[],rest.take j,rest.drop j,[]]
      verify "all member cuts" (Incremental.decode 8 chunks == some expected)
      count := count+1
    let earlier := Incremental.decode 8 [input.take i]
    verify "member EOF" (earlier == Gzip.decode 8 (input.take i))
  for k in [:8] do
    verify "cumulative credit" ((Incremental.decode k [first,smallest,second]).isNone)
  let historyLeak := Gzip.wrap {} [1,1,1] (Deflate.serializeFixed [.copy 1 3])
  verify "fresh history" ((Incremental.decode 4 [first,historyLeak]).isNone)
  verify "junk after valid member" ((Incremental.decode 8 [input,[0]]).isNone)
  let broken := second.modify (second.length-8) (· ^^^ 1)
  verify "late corruption" ((Incremental.decode 8 [first,smallest,broken]).isNone)
  let many := (List.replicate 257 smallest).flatten
  let .ok ([],pos) := Incremental.advance (Incremental.start 0) many
    | throw <| IO.userError "many empty members"
  verify "many compact members" (pos.final && pos.budget == 0)
  IO.println s!"checked {count} gzip file partitions, empty members, resets and late failures"

end Checks
