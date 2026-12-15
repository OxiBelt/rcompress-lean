import RCompress.Experiments.RepeatLimits

open RCompress Deflate Deflate.Describe Deflate.Describe.Number

namespace DZCouponStudy

def run (r s : Nat) (seed : Bool) : IO Unit := do
  let p := fun i : Nat => if i == 16 then r else if i == 17 then s else 1
  let mut checked := 0
  let mut revised := 0
  let mut better := 0
  let mut shorter := 0
  let mut longer := 0
  let mut saved := 0
  for d in [:4] do
    for a in [:12] do
      for b in [:10] do
        for t in [:3] do
          let c : Counts := ⟨d,a,b,t⟩
          let lo := c.least
          let hi := c.most
          for n in [lo,lo+1,lo+3,lo+5,lo+6,(lo+hi)/2,hi-1,hi].eraseDups do
            if Legal p 0 seed n c then
              checked := checked+1
              let z := batch p 0 seed n c
              let base := bill p 0 c
              let next := bill p 0 z
              unless decide (Legal p 0 seed n z) && decide (Reduced p 0 seed z) &&
                  next ≤ base && z.d == c.d && z.t == c.t && batch p 0 seed n z == z do
                throw <| IO.userError "replacement"
              if z != c then
                revised := revised+1
                better := better+(decide (next < base)).toNat
                shorter := shorter+(decide (z.calls < c.calls)).toNat
                longer := longer+(decide (z.calls > c.calls)).toNat
                saved := max saved (base-next)
  IO.println s!"{seed},{r},{s},{checked},{revised},{better},{shorter},{longer},{saved}"

end DZCouponStudy

def main : IO Unit := do
  IO.println "seed,price16,price17,legal,changed,cheaper,fewer,more,max_saving"
  for seed in [false,true] do
    for r in [:8] do
      for s in [:8] do DZCouponStudy.run r s seed
