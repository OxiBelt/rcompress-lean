import RCompress.Prefix.ProfileMinimum

open RCompress PrefixCode Threshold Zstd.Huffman

namespace ZProfileStudy

/-- Push mass forwards, independent of the backwards completion recurrence.
    State (used,open) counts internal nodes excluding the root, and
    the most recent open population. -/
def census : IO Unit := do
  let mut table := (Array.replicate (255*255) 0).set! 1 1
  IO.println "depth,states,arcs,signatures,direct,peak"
  for k in [:10] do
    let mut result := Array.replicate (255*255) 0
    let mut states := 0
    let mut arcs := 0
    let mut total := 0
    let mut direct := 0
    let mut peak := 0
    for i in [:table.size] do
      let mass := table[i]!
      if mass == 0 then continue
      states := states+1
      let used := i/255
      let pending := i%255
      for a in [:min (2*pending) (254-used)+1] do
        arcs := arcs+1
        total := total+mass
        if used+a ≤ 127 then direct := direct+mass
        peak := max peak a
        let j := (used+a)*255+a
        result := result.modify j (· + mass)
    table := result
    if k < 6 then
      unless Enumerate.count (k+1) 1 254 == total do
        throw <| IO.userError "small recurrence"
    if k == 9 && total != 43439245624 then throw <| IO.userError "cardinality"
    IO.println s!"{k+2},{states},{arcs},{total},{direct},{peak}"

def small : IO Unit := do
  let total := Enumerate.count 10 1 8
  let mut keys : Std.HashSet Nat := {}
  for i in [:total] do
    let trace := Enumerate.unrank 10 1 8 i
    let widths := Threshold.realize trace
    unless Enumerate.rank 8 trace == i && Threshold.profile widths == trace do
      throw <| IO.userError "rank"
    let peak := Training.top widths
    let data := Dyadic.send (Training.spell widths peak)
    let some (book,[]) := readBook data | throw <| IO.userError "header"
    let key := (Threshold.pack book.widths).toNat
    unless book.widths == widths && data.length ≤ 108 && !keys.contains key do
      throw <| IO.userError "class"
    keys := keys.insert key
  unless total == 115 do throw <| IO.userError "leaf count"

end ZProfileStudy

def main : IO Unit := do
  ZProfileStudy.small
  ZProfileStudy.census
