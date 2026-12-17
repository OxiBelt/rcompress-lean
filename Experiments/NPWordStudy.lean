import RCompress.Algorithms.Reservation.GrowthWords

namespace Experiments.NPWordStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Marks

def run : IO Unit := do
  IO.println "initial,writes,checks,maxSize,gapWords,rewrites"
  for n in [0,1,2,3,4,8,16,63,64,65,257] do
    let b : Marks.Words := (Array.range n).map fun j => UInt64.ofNat (j+1)
    let mut checks := 0
    let mut large := 0
    let mut gaps := 0
    let mut overwrites := 0
    let mut count := 0
    for q in [0,1,2,3,7,31,63,64,65,127,128,511,n-1,n,n+1] do
      for x in [0,1,2^32,2^64-1] do
        let v := UInt64.ofNat x
        let t := Marks.put b q v
        unless t.size == max n (q+1) do throw <| IO.userError "allocation"
        for i in [0:t.size+3] do
          let old := if i < n then UInt64.ofNat (i+1) else 0
          unless Marks.word t i == (if i == q then v else old) do throw <| IO.userError "word"
          checks := checks+1
        if q < n then overwrites := overwrites+1
        gaps := gaps+(q-n)
        large := max large t.size
        count := count+1
    IO.println s!"{n},{count},{checks},{large},{gaps},{overwrites}"

end Experiments.NPWordStudy
