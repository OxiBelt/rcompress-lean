import Checks.Common

namespace Checks
open RCompress LZ Deflate Deflate.Reprice

def feeOrder : IO Unit := do
  let mut total := 0
  for xs in Experiments.boundedWords 7 do
    let h : Bytes := [0,1,0,0]
    let t := indexed h xs 1 12
    let g := t.graph
    let b := (t.start (Graph.order limits _ 1 12) coder).book
    for ds in [b.distances.toArray,#[2,1,2],#[4,2,3,4,0,1]] do
      for z in [0,hard xs] do
        let flags := flags ds z
        let f := fromDistance ds z
        let accept := readyAt flags
        verify "30 flags" (flags.size == 30)
        for i in [:g.input.size] do
          let js := g.eligible i
          let eager := g.ranked f i
          verify "stable span identity" (g.deferred f i == eager && g.guided f accept i == eager)
          let a := g.baseline i js
          let w := g.survey f accept i 2 js
          verify "modeled costs" (a.bytes == g.ordinary i js && a.sort == (g.candidates i).length &&
            w.bytes == g.expense f i 2 js && w.bytes ≤ a.bytes + js.length &&
            w.sort ≤ js.length && w.guards ≤ js.length)
          total := total+1
  for ds in [#[2,1,2],#[0],(List.range 30).map (fun i => (i*i)%16) |>.toArray] do
    for z in [0,1,8,1024] do
      let a := flags ds z
      let f := fromDistance ds z
      let mut suffix := f 32768
      for k in [:32768] do
        let d := 32768-k
        suffix := min suffix (f d)
        verify "exact suffix minimum" (readyAt a d == (f d == suffix))
  let plan : List Policy := [.explore 8,.strict,.strict]
  for xs in [[],[1,0],List.replicate 512 0, (List.range 517).map fun i => UInt8.ofNat ((i*i/11)%17)] do
    for depth in [0,1,16] do
      let original := Reprice.compress 7 depth plan [] xs
      for method in [Method.eager,.deferred,.guided] do
        verify "exact bytes" (method.compress 7 depth plan [] xs == original)
  IO.println s!"fee ordering, {total} rows, 393216 suffix minima and exact stream identities passed"

end Checks
