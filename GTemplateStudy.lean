import RCompress.Formats.Gzip.ValidationTemplate

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

namespace GTemplateStudy

def trial (l : UInt8) : IO Unit := do
  let a := (bytes (Fan.layout l 0)).toArray
  let probes := Fan.sites l
  let plan := Fan.plan l
  unless a.size == 65284+l.toNat && probes.length == 767 &&
      probes.eraseDups == probes && !probes.contains 3 do throw <| IO.userError "sites"
  let mut forced := 0
  let mut alternate := 0
  let mut gaps := 0
  for i in probes do
    let lane := (i-(4+l.toNat))%256
    let value : UInt8 := if i == 1 then 0 else if i == 2 then l+2 else
      if lane == 1 then 0 else if lane == 2 then 251 else 255
    let bad := a.set! i value
    unless !Check.region bad 0 bad.size && !(play bad plan 0).1 do
      throw <| IO.userError "sensitivity"
    forced := forced+1
    if i > 3 then
      let jump := bad.set! 3 255
      unless Check.region jump 0 jump.size && reads jump 0 jump.size == 3 do
        throw <| IO.userError "payload"
      let answer := play jump plan 0
      unless answer.1 do throw <| IO.userError "fallback"
      alternate := alternate+1
      gaps := max gaps (answer.2-3)
  IO.println s!"{l.toNat},{a.size},{forced},{alternate},{gaps}"

end GTemplateStudy

def main : IO Unit := do
  IO.println "low,bytes,forced,accepted_after_jump,largest_fallback_loss"
  for l in [0,1,7,13,63,127,248,249,250,251] do GTemplateStudy.trial l
