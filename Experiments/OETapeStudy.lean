import RCompress.Formats.Container.Rolling.TapeInterval

namespace Experiments.OETapeStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "window,states,checks,empty,bytes,crossed"
  for w in [0,1,2,7,31,1008] do
    let mut states := 0
    let mut checks := 0
    let mut empty := 0
    let mut readCount := 0
    let mut crossed := 0
    for n in [0,1,w-1,w,w+1,2*w+13] do
      let old := (List.range n).map fun i => UInt8.ofNat (i*43+2)
      let a := LZ.Ring.load (LZ.Ring.create w) old
      for k in [0,1,7,31] do
        let extra := List.replicate k (197 : UInt8)
        let xs := old++extra
        let t : LZ.Tape := ⟨a,extra.toArray⟩
        for lo in [n-a.used,n-a.used/2,n,n+1,n+k,n+k+7] do
          for hi in [0,lo-1,lo,lo+1,n,n+1,n+k,n+k+7] do
            let x := fetch t xs.length lo hi
            unless x == portion xs lo hi do throw <| IO.userError "source"
            if x.isEmpty then empty := empty+1
            if lo < n && n < lo+x.length then crossed := crossed+1
            checks := checks+1
            readCount := readCount+x.length
        states := states+1
    IO.println s!"{w},{states},{checks},{empty},{readCount},{crossed}"

end Experiments.OETapeStudy
