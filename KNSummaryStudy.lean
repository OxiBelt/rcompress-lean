import RCompress.Formats.Deflate.Coupled.WindowSummary

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "first,spread,bytes,chunk,total_chunks,nine_bit,low,high,admitted"
  for first in [0,48,137,144,192,236] do
    for d in [0,7,14,15,19] do
      let xs := (List.range 1025).map (fun i => UInt8.ofNat (first+((7*i+i/5)%(d+1))))
      let exact := measure xs
      for w in [1,2,3,4,7,8,31,64,1024,1025,1026] do
        let rows := (List.range ((xs.length+w-1)/w)).map (fun j => measure ((xs.drop (w*j)).take w))
        let r := rows.foldr Summary.join {}
        unless r == exact && r.n == xs.length && r.tall == expensive xs &&
            r.windows == bounds xs do throw <| IO.userError "summary"
        IO.println s!"{first},{d},{r.n},{w},{rows.length},{r.tall},{r.windows.lo.val},{r.windows.hi.val},{(chooseFrom r.windows).isSome}"
