import RCompress.Formats.Zstd.Catalogue.SourceBinding

namespace Experiments.NHIdentityStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "slot,label,registered,bytes,status"
  for id in [0,13,32768,2^31,2^32-1,2^32] do
    let first := Source.raw id (List.replicate 8 1)
    for key in ([0,id,id+1] : List Nat).eraseDups do
      for provided in [false,true] do
        let cfg := Contract.mk 131072 .rfc .assigned (fun _ => if provided then some first else none)
        for n in [7,8,9] do
          let src := Source.raw id (List.replicate n 1)
          let actual := match openEntry cfg ⟨key,src⟩ with
            | .ok _ => "ok"
            | .error (.malformed _) => "malformed"
            | .error (.mismatch ..) => "mismatch"
            | .error (.refused _) => "refused"
            | .error (.duplicate _) => "duplicate"
          let expected := if n < 8 || 2^32 ≤ id then "malformed"
            else if key != 0 && key != id then "mismatch"
            else if decide (Reserved id) && !(provided && n == 8) then "refused"
            else "ok"
          unless expected == actual do throw <| IO.userError "source binding"
          IO.println s!"{key},{id},{provided},{n},{actual}"

end Experiments.NHIdentityStudy
