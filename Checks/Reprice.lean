import Checks.Common

namespace Checks
open RCompress LZ Deflate Deflate.Reprice

def reprice : IO Unit := do
  let mut count := 0
  let mut attempts := 0
  for h in [[],[0,0]] do
    for xs in Experiments.boundedWords 8 do
      let all := enumerate limits h xs
      attempts := attempts + all.length
      let task := indexed h xs 1 32768
      for z in [hard xs,2] do
        let f := paid Trap.books z
        let pick := task.path Trap.books z
        let score := f pick
        verify "arbitrary distance prices" (all.contains pick && all.all (fun ts => score ≤ f ts))
        if z == hard xs then verify "unsupported offset" (score < z)
        count := count+1
  verify "nearer is dearer" ((indexed [0,0] [0,0,0] 1 2).path Trap.books 145 == [.copy 2 3])
  let exampleWord : Bytes := [0,0,0,0]
  let u := first [] exampleWord 1 32768
  verify "locked to a suboptimal support" (bestPrice u.tokens == 6 &&
    bestPrice (freeze _ u).tokens == 6 && bestPrice (Reprice.oracle [] exampleWord) == 5)
  let task := indexed [] [0,0,0,0,1,0,1,0,0,0] 1 32768
  let s := task.start (Graph.order limits _ 1 32768) coder
  let f := freeze task s
  let b := learn task coder f.tokens f.here
  verify "header matters" (f.score == 116 && b.score == 118 && (pass coder task s .strict).score == 116)
  let actions : List Policy := [.explore 0,.explore 8,.strict,.strict]
  for xs in [[],[1], [1,1,1,1,2,3,2,2,2],List.replicate 517 0,
      (List.range 256).map UInt8.ofNat,List.flatten (List.replicate 32 [1,2,1,2,3,1,2])] do
    for d in [0,8] do
      let task := indexed [] xs 1 d
      let s := task.start (Graph.order limits _ 1 d) coder
      let mut path := s
      for action in actions do
        let next := pass coder task path action
        verify "path and header" (next.score ≤ path.score && next.raw.length == (next.score+7)/8 &&
          inflate xs.length next.raw == some xs)
        path := next
      let out := compress 1 d actions [] xs
      verify "old match baseline" (out == s.pick path &&
        out.length ≤ (Training.compress (Training.shortest 1 d) [] xs).length)
      verify "gzip" (Gzip.decode xs.length (gzip 1 d actions xs) == some xs)
      for preset in [none,some [1,2,1,2,3,1,2]] do
        verify "zlib" (Zlib.decode preset xs.length (zlib 1 d actions preset xs) == some xs)
  IO.println s!"checked {count} priced minima over {attempts} paths at two fees and mixed wrappers"

end Checks
