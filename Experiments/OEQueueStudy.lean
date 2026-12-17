import RCompress.Formats.Container.Rolling.DeliveryQueue

namespace Experiments.OEQueueStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "front,rear,cases,rotations,pushed,moved,popped,held"
  for a in [0,1,2,7,63,1024] do
    for b in [0,1,4,31,129] do
      let q : Pending := ⟨List.replicate a 95,((List.range b).map UInt8.ofNat).reverse⟩
      let mut checked := 0
      let mut rotated := 0
      let mut pushed := 0
      let mut moved := 0
      let mut popped := 0
      let mut rest := 0
      for m in [0,1,7,65] do
        let data := List.replicate m (177 : UInt8)
        let added := q.put data
        let xs := q.view ++ data
        for n in [0,1,a-1,a,a+1,a+b,a+b+1,xs.length,xs.length+1] do
          let (part,left) := added.pop n
          unless part == xs.take n && left.view == xs.drop n &&
              added.turns n + left.rear.length ≤ b+m do throw <| IO.userError "queue"
          if added.turns n > 0 then rotated := rotated+1
          checked := checked+1
          pushed := pushed+m
          moved := moved+added.turns n
          popped := popped+part.length
          rest := rest+left.view.length
      IO.println s!"{a},{b},{checked},{rotated},{pushed},{moved},{popped},{rest}"

end Experiments.OEQueueStudy
