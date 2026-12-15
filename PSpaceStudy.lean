import RCompress.Algorithms.Waves.SearchSpace

open RCompress LZ LZ.Wave Joint

namespace PSpaceStudy

def test (id : Nat) (v : Bytes) (w : Nat) : IO Unit := do
  let g := StateExample.tariff
  let a := Graph.indexed ⟨64,3,24⟩ v.toArray 17 10
  let tab := build g a w 32 v.length
  let mut observed := 0
  let mut peak := 0
  let mut cap := 0
  let mut payload := 0
  let mut proposal := 0
  for i in [:v.length+1] do
    let xs := fetch a.input.size tab i
    let n := v.length-i
    let bits := (xs.map (fun z => z.code.bits)).max?.getD 0
    let bound := 2*min (bits+1) ((n+1)*w)
    let codes := xs.map fun x => (x.code.state,x.code.bits)
    let waves := xs.map fun x => (x.code.state,x.back)
    unless xs.length ≤ bound && codes.eraseDups.length == xs.length &&
        waves.eraseDups.length == xs.length do throw <| IO.userError "width"
    for x in xs do
      unless x.code.tags.length == x.tokens.length && x.tokens.length ≤ n do
        throw <| IO.userError "path"
      payload := payload+x.tokens.length
    cap := cap+bound
    observed := observed+xs.length
    peak := max peak xs.length
    proposal := proposal+(Joint.expand g a w 32 i (fetch a.input.size tab)).length
  IO.println s!"{id},{w},{v.length},{observed},{peak},{cap},{payload},{proposal}"

end PSpaceStudy

def main : IO Unit := do
  IO.println "case,width,length,labels,peak,combined_bound,token_occurrences,generated"
  let data : List Bytes := [[],[1],List.replicate 48 1,List.replicate 48 0,
    (List.range 80).map (fun i => UInt8.ofNat (i%3)),
    (List.range 96).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  for (v,id) in data.zipIdx do
    for w in [1,2,4,7,8,12,16,32] do PSpaceStudy.test id v w
