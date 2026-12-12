import Checks.Common

namespace Checks
open RCompress Zstd Group

def groups : IO Unit := do
  let mut attempts := 0
  let mut assignmentsTried := 0
  let r : Repeats := ⟨1,2,4⟩
  for xs in Experiments.boundedWords 8 do
    for ts in LZ.enumerate Group.limits [] xs do
      let lit := Group.pool ts
      let qs := Group.groups 0 ts
      let tail := endpoint r qs
      let alt := optimize true r qs
      verify "group account" (lit.length + 3*qs.length ≤ xs.length)
      for rule in [WindowRule.rfc,WindowRule.inclusive] do
        verify "group output" (executeIndexed (ctx rule) r [7,7] lit xs.length alt == some (xs,tail))
      let some (trace,final) := requests r qs | throw <| IO.userError "missing direct realization"
      verify "explicit terminal history" (final == tail)
      let bytes := (Group.pack alt).length
      for (vs,state) in assignments r trace do
        if state == final then
          let test := retag qs vs
          verify "fixed-request minimum" (bytes ≤ (Group.pack test).length)
          assignmentsTried := assignmentsTried+1
      attempts := attempts+1
  IO.println s!"checked {attempts} parse projections, {assignmentsTried} terminal-preserving assignments"
  let direct := engine (greedy 32 12) false
  let priced := engine (greedy 32 12) true
  let other := engine (greedy 1 1) true
  let both := portfolio priced other
  let a := Experiments.BlockSwitch.source
  for xs in [[],[10],[2,3,2,4,255,1],a,a ++ a,a ++ [1,2] ++ a,List.replicate 140 5,
      (List.range 777).map fun i => UInt8.ofNat ((i%13)*7)] do
    for width in [0,16,17,128,131072,131073] do
      let first := Group.frame direct width xs
      let second := Group.frame priced width xs
      let best := Group.frame both width xs
      verify "group wire bound" (second.length ≤ first.length && best.length ≤ first.length)
      verify "block extent" (best.length ≤ 6 + xs.length + 3*(turns xs (Group.width width)+1))
      for wire in [first,second,best] do
        verify "group wire decode" (Zstd.decode http xs.length wire == some xs)
        verify "inclusive decode" (Zstd.decode (profile .inclusive) xs.length wire == some xs)
        if !xs.isEmpty then verify "group output cap" ((Zstd.decode http (xs.length-1) wire).isNone)
        if width ≥ 131072 then verify "plain bound" (wire.length ≤ (encodePlain xs).length)
        verify "truncation" ((Zstd.decode http xs.length wire.dropLast).isNone)
  let src := Experiments.MaxSequences.source 43690
  for b in [false,true] do
    let wire := Experiments.MaxSequences.frame b 43690
    verify "maximum sequence capacity" (Zstd.decode http 131072 wire == some src)
    verify "maximum sequence extent" (wire.length == if b then 81936 else 92858)
  IO.println "Zstandard block selection, independent histories and 43,690 sequences passed"

end Checks
