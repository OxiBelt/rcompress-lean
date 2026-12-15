import RCompress.Formats.Gzip.HeaderPairBound

open RCompress Gzip Gzip.Resume

namespace GPairStudy

def points := Id.run do
  let mut xs := #[]
  for i in [:6] do
    for b in [false,true] do
      let n := i+1+b.toNat
      for delta in [0,1,0x10000,0x1000000] do
        xs := xs.push (Point.mk ⟨i%65536,Nat.mod_lt _ (by decide)⟩ b
          (CRC.unticks (8*n) delta))
  return xs

def whole (xs : Bytes) : Bool :=
  match readHeader xs with
  | some (_,[]) => true
  | _ => false

/-- The finite oracle tests completions contributed by every
    candidate state. The proof compares all byte strings. -/
def compare : IO Unit := do
  let probes := points.toList.flatMap fun p => [p.probe 0,p.probe 1,p.probe 2]
  let table := points.map fun p => probes.map fun ys => whole (p.opening++ys)
  let mut sizes := Array.replicate 13 (Array.replicate 4 0)
  let mut calls := 0
  for a in [:points.size] do
    for b in [:points.size] do
      if a == b then continue
      let some p := points[a]? | throw <| IO.userError "left"
      let some q := points[b]? | throw <| IO.userError "right"
      let data := p.witness q
      unless whole (p.opening++data) != whole (q.opening++data) do
        throw <| IO.userError "no separation"
      let mut fee := 14
      for u in table[a]!, v in table[b]!, e in probes do
        if u != v then fee := min fee e.length
      unless fee == data.length do throw <| IO.userError "fee"
      let classId := if p.n != q.n || p.comment != q.comment then 3 else p.advance q
      sizes := sizes.modify fee fun row => row.modify classId (·+1)
      calls := calls+1
  IO.println "length,zero,one,two,layout"
  for i in [:sizes.size] do
    let r := sizes[i]!
    if r.toList.sum > 0 then IO.println s!"{i},{r[0]!},{r[1]!},{r[2]!},{r[3]!}"
  unless calls == 2256 && (sizes.toList.map (·.toList.sum)).sum == calls do
    throw <| IO.userError "census"

end GPairStudy

def main : IO Unit := GPairStudy.compare
