import RCompress.Algorithms.Waves.BandProbes

open RCompress LZ LZ.Wave Rebase

namespace WProbeStudy

def test (id r : Nat) (ts : List Token) : IO Unit := do
  let menu := Profile.menu r
  let f : Fee := fun m => (m.stages+2)%5
  let p : Limits := ⟨128,3,258⟩
  let h := (List.range 32).map UInt8.ofNat
  let mut probes := 0
  let mut positions := 0
  let mut accepted := 0
  let mut refused := 0
  let mut cases := 0
  for credit in [0,15,64,256] do
    for allowed in [1,7,32,256] do
      for budget in [0,3,5,8,12,18,40,130] do
        let got := Folded.plan p h.length credit ts menu f budget allowed
        let ref := Policy.plan p h.length credit ts menu f budget allowed
        let amount := Folded.visits p h.length credit ts menu f budget allowed
        unless got == ref && amount ≤ credit*Folded.levels menu do
          throw <| IO.userError "refinement"
        if got == .refused then
          unless amount == 0 do throw <| IO.userError "preflight"
          refused := refused+1
        else
          let q := Folded.query ts menu f budget (min allowed p.window)
          probes := probes+q.2
          if let .chosen z := got then
            unless z.run menu h ts == decode p h ts do throw <| IO.userError "bytes"
            accepted := accepted+1
        positions := positions+amount
        cases := cases+1
  IO.println s!"{id},{2^r},{cases},{refused},{accepted},{probes},{positions}"

end WProbeStudy

def main : IO Unit := do
  IO.println "case,width,queries,refused,chosen,probes,positions"
  let inputs : List (List Token) :=
    [[],[.lit 2],[.copy 1 63],[.copy 2 18,.lit 9,.copy 7 24],
     [.copy 23 7,.copy 1 33],[.copy 1 (2^63)],[.lit 7,.copy 40 3]]
  for (ts,id) in inputs.zipIdx do
    for r in [0,2,3,4,5] do WProbeStudy.test id r ts
