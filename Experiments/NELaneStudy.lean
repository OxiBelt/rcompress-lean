import RCompress.Algorithms.Seeds.BorrowedLanes

namespace Experiments.NELaneStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "lanes,copies,beyondBase,straddling,overlap,lanesRead"
  for width in [0,1,2,3,4,7,8,16,31,64] do
    let mut copies := 0
    let mut beyond := 0
    let mut straddling := 0
    let mut overlaps := 0
    let mut reads := 0
    for m in [0,1,4,7,31] do
      for n in [0,1,2,3,7,16] do
        let a := (List.range m).toArray.map (fun i => (i*19+33).toUInt8)
        let x := (List.range n).map (fun i => (i*11+84).toUInt8)
        let s := (compact 16 a).append x
        for d in [1:min 16 s.available+1] do
          for k in [0,1,d-1,d,d+1,2*d+7,65] do
            let v := s.vector d k width
            unless v == s.serial d k && v == s.copy d k do
              throw <| IO.userError "lane replay"
            copies := copies+1
            reads := reads+k
            if s.base.cells.size < d then beyond := beyond+1
            if 0 < n && n < d && d-n < k then straddling := straddling+1
            if d < k then overlaps := overlaps+1
    IO.println s!"{width},{copies},{beyond},{straddling},{overlaps},{reads}"

end Experiments.NELaneStudy
