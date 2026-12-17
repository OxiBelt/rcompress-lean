import RCompress.Formats.Brotli.Snapshots.Order.LinkTable

namespace Experiments.MMCompactStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

def run : IO Unit := do
  IO.println "labels,case,slots,bytes,verified,score,order"
  for n in [0,1,2,4,7,8,12,15,16] do
    for mode in [:4] do
      let gain := fun m : Nat => match mode with
        | 0 => 0
        | 1 => 2^24-1
        | 2 => (17*m+m*m%137+73)%4096
        | _ => if m%11 == 0 then 19 else 7
      let a := OrderDP.packed.tabulate n gain (2^n)
      let exact := direct.tabulate n gain (2^n)
      let mut checked := 0
      for (v,i) in a.zipIdx do
        unless OrderDP.packed.get v == direct.lookup exact i do throw <| IO.userError "packed"
        checked := checked+1
      let r := OrderDP.packed.recover n a
      unless r == direct.recover n exact && objective gain r.rev.reverse == r.total do
        throw <| IO.userError "root"
      let path := String.intercalate "." (r.rev.reverse.map toString)
      IO.println s!"{n},{mode},{a.size},{4*a.size},{checked},{r.total},{path}"

end Experiments.MMCompactStudy
