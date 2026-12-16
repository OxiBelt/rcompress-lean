import RCompress.Formats.Brotli.Scalars.MaskCriterion

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "modulus,deltas,admitted,signedGap,aliases"
  for m in [1,128,2048,65536,2097152] do
    let mut active := 0
    let mut total := 0
    for d in [:m] do
      let rule := Mask.select m d
      if rule != .reject then
        active := active+1
        total := total+65536/rule.step
        unless decide (rule.Allows rule.first) && addend rule.first.val%m == d do
          throw <| IO.userError "mask"
    unless total == 65536 && active == min m 65536 do throw <| IO.userError "coverage"
    IO.println s!"{m},{m},{active},{m-active},{total}"
