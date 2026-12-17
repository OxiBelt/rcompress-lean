import RCompress.Algorithms.Reservation.RepackTape

namespace Experiments.NXTapeStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "old,states,plans,checked,occupied,padding,blocked,fromOutput,fromRing"
  for old in [0,1,2,3,7,8,15,31,63,128,257] do
    let mut n := 0
    let mut safe := 0
    let mut reads := 0
    let mut spare := 0
    let mut states := 0
    let mut localCount := 0
    let mut copied := 0
    for len in [0,1,2,old/2,old,old+1,2*old+7] do
      let h := (List.range len).map fun i => UInt8.ofNat (11*i+3)
      let ring := (Ring.create old).load h
      for extra in [0,1,2,old/2,old,old+1,2*old+17] do
        let packet := (List.range extra).map fun j => UInt8.ofNat (j*137+95)
        let t : Tape := ⟨ring,packet.toArray⟩
        let data := h++packet
        states := states+1
        for cap in [0,1,2,old,old+1,old+extra,old+extra+1,2*old+1] do
          n := n+1
          if t.available < min cap data.length then continue
          let output := Batch.repack t cap
          unless output.retained == retain cap data && output.cells.size == cap do
            throw <| IO.userError "actual"
          for i in [output.used:cap] do
            unless output.cells[i]? == some 0 do throw <| IO.userError "spare"
          reads := reads+output.used
          spare := spare+(cap-output.used)
          safe := safe+1
          localCount := localCount + min output.used extra
          copied := copied + (output.used-extra)
    IO.println s!"{old},{states},{n},{safe},{reads},{spare},{n-safe},{localCount},{copied}"

end Experiments.NXTapeStudy
