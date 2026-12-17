import RCompress.Formats.Container.Rolling.SpillInterval

namespace Experiments.OECutStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,scenarios,newReads,due,remainder,held,duplicateAvoided"
  for n in [0,1,3,7,17,64] do
    let xs := (List.range n).map UInt8.ofNat
    let mut runs := 0
    let mut reads := 0
    let mut returned := 0
    let mut left := 0
    let mut live := 0
    let mut shared := 0
    for first in [0,n/3,n/2,n] do
      for last in [first,max first (n/2),n] do
        for sent in [0,first/2,first,first+1,n,n+7] do
          let old := portion xs sent first
          let q : Pending := ⟨old.take (old.length/2),(old.drop (old.length/2)).reverse⟩
          for k in [0,1,n/2,n,n+7] do
            let (lo,hi) := request sent k first last
            let extra := portion xs lo hi
            let (out,rest) := q.issue extra k
            let used := n-last
            unless out == (xs.drop sent).take k && rest.view == portion xs (sent+k) last &&
                rest.view.length+used == max used (n-(sent+k)) do throw <| IO.userError "coverage"
            runs := runs+1
            reads := reads+extra.length
            returned := returned+out.length
            left := left+rest.view.length
            live := live+used
            shared := shared+min used (n-(sent+k))
    IO.println s!"{n},{runs},{reads},{returned},{left},{live},{shared}"

end Experiments.OECutStudy
