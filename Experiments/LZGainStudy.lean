import RCompress.Formats.Shared.Search.Share.ActivationCredit

namespace Experiments.LZGainStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "classes,profile,directAndPost,freeProjection,credit,users"
  for n in [0,1,2,3,7,32,64,128,255] do
    let js := (List.range n).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],.moving true,[]⟩ [(0,i)]
    for m in [0,3,9,27,63,255] do
      let t : Tariff := ⟨0,fun j a =>
        let k := (j.shape.lead.headD 0).toNat
        match a with
        | .scan => (k*29)%100
        | .post => (k*13+31)%87
        | .project => (k*5)%32+m⟩
      let baseline := t.total js t.closed
      let opt := t.total js t.enabled
      let users := (js.filter fun j => t.enabled j == .project).length
      unless baseline == opt+t.gain js && (t.gain js != 0) == (users != 0) do
        throw <| IO.userError "credit"
      IO.println s!"{n},{m},{baseline},{opt},{t.gain js},{users}"

end Experiments.LZGainStudy
