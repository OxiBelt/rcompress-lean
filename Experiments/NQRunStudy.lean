import RCompress.Algorithms.Reservation.PriceConstraints
import RCompress.Algorithms.Reservation.LimitEquivalence

namespace Experiments.NQRunStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Plan RCompress.LZ.Reservation.Marks
open RCompress.LZ.Reservation.Marks.Capped

def run : IO Unit := do
  IO.println "setting,queries,authorized,refused,completed,impossible,checks"
  for d in [1,2,3,5,8] do
    if pos : 0 < d then
      let mut count := 0
      let mut accepted := 0
      let mut positive := 0
      let mut checks := 0
      for (h,b,r) in [(d,2*d,7*d),(2*d,3*d,3*d),(2*d,3*d,4*d),(d+1,3*d,7*d),
          (4*d,5*d,4*d),(9*d,10*d,9*d)] do
        let p := ratio h b r d pos
        for v in [0,1,2,3,7,16,31,63,127,257,511,4096] do
          let ref := buildPacked p v
          let u := observed ref
          for words in [0,u.words-1,u.words,u.words+1] do
            for reads in [0,u.reads-1,u.reads,u.reads+1] do
              count := count+1
              let q : Resources := ⟨words,reads⟩
              let ok := decide (Allows q u)
              match answer (attempt p q v),ref with
              | none,_ => unless !ok do throw <| IO.userError "false refusal"
              | some (.ok m),.ok s =>
                unless ok && m.bits == s.bits && m.size == s.size && m.high == s.high &&
                    m.reads == s.reads && m.cursor == s.cursor && m.probes == s.probes do
                  throw <| IO.userError "changed table"
                accepted := accepted+1
                positive := positive+1
              | some (.error e),.error f =>
                unless ok && e.stop == f.stop && e.reads == f.reads && e.words == f.words do
                  throw <| IO.userError "changed failure"
                accepted := accepted+1
              | _,_ => throw <| IO.userError "wrong outcome"
              checks := checks+1
      IO.println s!"{d},{count},{accepted},{count-accepted},{positive},{accepted-positive},{checks}"

end Experiments.NQRunStudy
