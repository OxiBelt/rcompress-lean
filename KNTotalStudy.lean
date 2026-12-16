import RCompress.Formats.Deflate.Coupled.WindowMinimum

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,span,length,candidates,minimum,ties,different_wire"
  for start in [0,18,48,103,138,144,157,208,241] do
    for d in [0,1,9,14,15] do
      for n in [0,1,2,8,14,15,16,17,18,19,20,21,22,23,24,25,31,64] do
        let xs := (List.range n).map (fun i => UInt8.ofNat (start+(i%(d+1))))
        let candidates := (List.finRange 242).filter
          (fun a => xs.all (fun x => decide (contains a x)))
        let fees := (RCompress.Deflate.store xs).length :: (fixed xs).length ::
          candidates.map (fun a => (store a xs).size)
        let v := write xs true
        let u := write xs false
        unless fees.min? == some v.length && u.length == v.length do
          throw <| IO.userError "portfolio"
        IO.println s!"{start},{d},{n},{fees.length},{v.length},{fees.count v.length},{v != u}"
