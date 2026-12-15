import RCompress.Algorithms.Waves.MatchOrder

open RCompress LZ LZ.Wave Joint

namespace POrderMatchStudy

def model : Tariff Bool Nat where
  initial := false
  finish _ := some 0
  offers t s := match t with
    | .copy d n =>
      [⟨false,d,5+d.log2⟩,⟨true,2*d,if s then 7+(n+d)%4 else 6+d%3⟩]
    | .lit _ => [⟨s,0,8⟩]

def test (w cap : Nat) : IO Unit := do
  let mut pairs := 0
  let mut safe := 0
  let mut codes := 0
  let mut both := 0
  let mut wrong := 0
  for n in [3,4,5,7,9,14,16,32] do
    for d in [1:cap+1] do
      for e in [1:cap+1] do
        let t := Token.copy d n
        let u := Token.copy e n
        let schedule := Direct.Shape.check w cap n d e
        let code := sim model [false,true] t u
        if schedule then safe := safe+1
        if code then codes := codes+1
        if code && schedule then both := both+1
        if !code && schedule && sim model [false] t u then wrong := wrong+1
        for s in [false,true] do
          for prev in [false,true] do
            let x := ((model.offers t s).filter (fun r => r.prior == prev)).map Offer.charge
            let y := ((model.offers u s).filter (fun r => r.prior == prev)).map Offer.charge
            if code && x.min?.getD 0 > y.min?.getD 0 then throw <| IO.userError "state"
        pairs := pairs+1
  IO.println s!"{w},{cap},{pairs},{safe},{codes},{both},{wrong}"

end POrderMatchStudy

def main : IO Unit := do
  IO.println "width,cap,candidates,schedule,coding,joint,incomplete_state_losses"
  for w in [2,3,4,5,6,8,12,16,24] do
    for cap in [w,2*w-2,2*w] do POrderMatchStudy.test w cap
