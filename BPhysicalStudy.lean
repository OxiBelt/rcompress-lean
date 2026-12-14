import RCompress.Algorithms.PhysicalPrice

open RCompress Wire Brotli Retention Common Shared Group Group.Real Group.Physical

namespace BPhysicalStudy

def check (s : Standard) (i length t : Nat) : IO Unit := do
  let dict := (files length).put
  let first := Real.sample ⟨i,true⟩ length t
  let word := encodeOne s dict length first
  let stop := length - 4
  let mut count := 0
  let mut hit := 0
  let mut smaller := 0
  for c in [0,1,2^i-1,2^i,2^i+1,t-1,t,t+1,stop].eraseDups do
    if c > stop then continue
    let probe := probeFile (length-c)
    let some b := Group.plan s true dict [first,probe] | throw <| IO.userError "group"
    let result := joinOne s dict length word probe
    unless result == optimalCut length b.clients && b.records.map Group.Record.decoded ==
        [List.replicate (size i+t) 65 ++ Sharp.text,[0,0,0,0]] do
      throw <| IO.userError "join"
    let opts := (List.range 53).map fun j => min t (size (j+10)-size i)
    let expect := (opts.filter (· ≤ c)).foldl max 0
    unless result == expect do throw <| IO.userError "enumeration"
    count := count+1
    if result == c then hit := hit+1
    if result < min c (expand word).cap then smaller := smaller+1
  IO.println s!"{i},{length},{t},{word.toNat},{count},{hit},{smaller}"

end BPhysicalStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "initial,dictionary,slack,code,pairs,accepted,bad_min"
  for length in [2048,4096] do
    for i in [10,11,12] do
      for slack in [1,1023,1024,1536,2048,3000,4092,4096] do
        BPhysicalStudy.check s i length slack
