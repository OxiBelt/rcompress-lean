import RCompress.Formats.Brotli.Scalars.ParameterInference

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "length,all,queries,allAliases,aliases512,aliases32,unique"
  let ps : List Parameter := [0,1,127,128,32767,32768,65535]
  for n in [:32] do
    for every in [false,true] do
      let mut classes := Array.replicate 4 0
      for i in [:64] do
        let xs := (List.range n).map fun j => UInt8.ofNat (73*i+19*j*i+7*j*j)
        for p in ps do
          let ys := applyUnits (.shift p.val) every xs
          let some s := inferShift every xs ys | throw <| IO.userError "lost source"
          let last := s.start+(s.count-1)*s.step
          let k := [65536,512,32,1].idxOf s.count
          unless s.count > 0 && p.val%s.step == s.start && last < 65536 && k < 4 &&
              applyUnits (.shift s.start) every xs == ys && applyUnits (.shift last) every xs == ys do
            throw <| IO.userError "span"
          classes := classes.modify k (·+1)
      IO.println s!"{n},{every},{64*ps.length},{classes[0]!},{classes[1]!},{classes[2]!},{classes[3]!}"
