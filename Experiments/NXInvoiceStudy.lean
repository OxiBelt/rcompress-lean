import RCompress.Algorithms.Reservation.CompleteOracle
import RCompress.Algorithms.Reservation.JumpPrices

namespace Experiments.NXInvoiceStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Buffer.Batch

def run : IO Unit := do
  IO.println "w,cases,positive,single,split,avoided,maximum"
  for w in [0:11] do
    let mut checks := 0
    let mut smaller := 0
    let mut one := 0
    let mut two := 0
    let mut peak := 0
    for plan in schedules w do
      let a := Buffer.init plan
      for i in [0:w+2] do
        let x := Batch.route a i
        for j in [i:w+2] do
          let y := Batch.route x j
          for n in [j:w+2] do
            let z := Batch.route y n
            let joined := Batch.route x n
            let flat := Batch.writes x.bill joined.bill
            let cuts := Batch.writes x.bill y.bill + Batch.writes y.bill z.bill
            let saved := if x.bill.held < y.bill.held && y.bill.held < z.bill.held then y.bill.held else 0
            unless joined == z && flat+saved == cuts && x.bill.writes+flat ≤ z.bill.writes do
              throw <| IO.userError "fee"
            if saved > 0 then smaller := smaller+1
            one := one+flat
            two := two+cuts
            peak := max peak saved
            checks := checks+1
    IO.println s!"{w},{checks},{smaller},{one},{two},{two-one},{peak}"

end Experiments.NXInvoiceStudy
