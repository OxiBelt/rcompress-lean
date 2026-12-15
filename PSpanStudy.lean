import RCompress.Algorithms.Waves.SpanFilter

open RCompress LZ LZ.Wave Joint

namespace PSpanStudy

def price (d : Nat) := d.log2

def test (v : Bytes) (id w cap : Nat) : IO Unit := do
  let a := Graph.indexed ⟨256,3,48⟩ v.toArray 31 12
  let mut jobs := 0
  let mut left := 0
  let mut before := 0
  let mut later := 0
  let mut probes := 0
  let mut cheap := 0
  for i in [:v.length] do
    let starts := Spans.allowed a cap i
    let kept := Spans.keep price a w cap i
    let raw := admitted a cap i
    let selected := Spans.edges price a w cap i
    for s in starts do
      unless kept.any (fun y => (Spans.order price w cap).test y s) do
        throw <| IO.userError "range"
    unless selected.all raw.contains && selected.length ≤ raw.length do
      throw <| IO.userError "projection"
    jobs := jobs+starts.length
    left := left+kept.length
    before := before+raw.length
    later := later+selected.length
    probes := probes+(Spans.order price w cap).cost starts
    if raw.length > selected.length then cheap := cheap+1
  IO.println s!"{id},{w},{cap},{jobs},{left},{before},{later},{probes},{cheap}"

end PSpanStudy

def main : IO Unit := do
  IO.println "case,width,allowance,intervals,kept,edges,kept_edges,comparisons,strict_positions"
  let data : List Bytes := [List.replicate 64 0,(List.range 80).map (fun i => UInt8.ofNat (i%4)),
    (List.range 96).map (fun i => UInt8.ofNat ((i/17+i)%5)),
    (List.range 128).map (fun i => UInt8.ofNat ((i*i+i/7)%17))]
  for (v,id) in data.zipIdx do
    for w in [4,8,16,24] do
      for cap in [w,2*w-2,64] do PSpanStudy.test v id w cap
