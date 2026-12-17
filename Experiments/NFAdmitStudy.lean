import RCompress.Algorithms.Checkpoint.SurveyEnvelope

namespace Experiments.NFAdmitStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "prefix,bytes,tail,credit,inspections,referenceWork,firstFailure"
  let p := Limits.mk 16 1 258
  let h : Bytes := [1,2,3,4]
  for count in [0,1,2,3,8,16,32,64] do
    for m in [1,3,7,16,32] do
      for tail in ["end","invalid","over"] do
        let bad := match tail with
          | "end" => []
          | "invalid" => [Token.copy 0 1]
          | _ => [Token.copy 17 259]
        let ts := List.replicate count (Token.copy 1 m) ++ bad
        for k in ([0,1,count*m-1,count*m,count*m+1,count*m+259] : List Nat).eraseDups do
          let probes := attempts p h.length k ts
          let cost := LZ.work p (start p h k) ts
          let fault := match survey p h.length k ts with
            | .ok _ => "none"
            | .error .invalid => "invalid"
            | .error .outputLimit => "limit"
          unless probes ≤ min ts.length (k+1) && 2*probes ≤ cost+1 do
            throw <| IO.userError "inspection boundary"
          if m == 1 && k == count && tail != "end" then
            unless probes == k+1 && 2*probes == cost+1 do throw <| IO.userError "attainment"
          IO.println s!"{count},{m},{tail},{k},{probes},{cost},{fault}"

end Experiments.NFAdmitStudy
