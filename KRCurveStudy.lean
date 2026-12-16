import RCompress.Formats.Zstd.Templates.Schedule.TightHorizon
import RCompress.Formats.Zstd.Templates.Schedule.Robust.HorizonCurves

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  let inputs : List (String × Bytes) := [
    ("ties",(List.replicate 24 Tie.xs).flatten),
    ("spaced",(Adverse.input 2 8).flatten),
    ("runs",List.replicate 912 88),
    ("narrow",(List.range 912).map (fun i => UInt8.ofNat (97+i%10))),
    ("wide",(List.range 912).map (fun i => UInt8.ofNat (79*i+153))),
    ("shift",(List.range 912).map (fun i => UInt8.ofNat (90*(i/114%3)+i%13)))]
  let widths := [16,19,37,38,39,57,76,114,152,228,456,912]
  let horizons := [1,2,3,4,7,12,64]
  let policies : List (Option Nat) := [none,some 0,some 3,some 6]
  IO.println "workload,width,horizon,cap,bytes,peakInput,stores,checks,frontier,deltaFromLocal"
  for (name,xs) in inputs do
    let pts := widths.flatMap fun n => horizons.flatMap fun h =>
      policies.map (fun b => metric n h b xs)
    let undominated := Robust.frontier pts
    unless !undominated.isEmpty do throw <| IO.userError "frontier"
    for p in pts do
      let v := code p.width p.horizon p.policy xs
      let ref := (metric p.width p.horizon none xs).bytes
      let label := (p.policy.map toString).getD "local"
      let limited := undominated.contains p
      unless v.length == p.bytes && readSeriesFast (Group.profile .rfc) xs.length v == some xs &&
          (limited || undominated.any fun t => decide (Dominates t p)) &&
          (!limited || p.probes == 0 || p.bytes < ref) do throw <| IO.userError "curve"
      let delta : Int := Int.ofNat p.bytes-Int.ofNat ref
      IO.println s!"{name},{p.width},{p.horizon},{label},{p.bytes},{p.retained},{p.writes},{p.probes},{limited},{delta}"
