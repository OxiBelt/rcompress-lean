import RCompress.Algorithms.Reservation.GrowingBank

namespace Experiments.OABankStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "limit,window,checks,shorter,spare,lookups,leadingZero"
  for k in [0,1,2,3,7,16,31,67,1024] do
    for w in [0,1,2,3,7,32,1024,2^30-16] do
      let mut tests := 0
      let mut lower := 0
      let mut spare := 0
      let mut hits := 0
      let mut missing := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        let q : Settings := ⟨pol,k⟩
        for n in [0,min 1 k,k/2,k] do
          let sent := (List.range n).map fun i => UInt8.ofNat (1+i%253)
          let base := Buffer.Batch.push (Buffer.create (q.plan w)) sent.toArray
          for t in [0,1,3,17] do
            let tail := List.replicate t (211 : UInt8)
            let b : Bank := ⟨⟨base.ring,tail.toArray⟩,n,{}⟩
            let h : History := ⟨(sent++tail).toArray,{}⟩
            unless b.size == h.bytes.size && min w b.size ≤ b.tape.available &&
                b.tape.available ≤ b.size && base.ring.cells.size ≤ min k w do
              throw <| IO.userError "occupancy"
            for d in [0,1,2,3,7,31,n,n+1,b.size,b.size+1] do
              if d ≤ w then
                unless b.prior d == h.prior d do throw <| IO.userError "prior"
                hits := hits+1
                if b.size < d then missing := missing+1
            if q.bound w < w then lower := lower+1
            if base.ring.used < base.ring.cells.size then spare := spare+1
            tests := tests+1
      IO.println s!"{k},{w},{tests},{lower},{spare},{hits},{missing}"

end Experiments.OABankStudy
