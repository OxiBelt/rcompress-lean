import RCompress.Formats.Gzip.ValidationReuse

open RCompress Gzip Gzip.Subfields Gzip.Subfields.Check

namespace GReuseStudy

def trial (l : UInt8) : IO Unit := do
  let a := (bytes (Fan.layout l 0)).toArray
  let direct := baseline a.size
  let old := Fan.plan l
  let changed := Fan.reuse l
  let mut saved := 0
  let mut loss := 0
  let mut cost := 0
  let mut checks := 0
  for h in [:256] do
    let b := a.set! 3 (UInt8.ofNat h)
    let x := play b changed 0
    let y := play b direct 0
    unless x == (true,767) && y == (true,3*(256-h)) do
      throw <| IO.userError "trace"
    saved := max saved (y.2-x.2)
    loss := max loss (x.2-y.2)
    cost := cost+x.2
    checks := checks+1
  let worst := (a.set! 3 255).set! (a.size-253) 255
  let target := play worst changed 0
  unless play worst direct 0 == (true,3) && play worst old 0 == (true,770) &&
      target == (true,768) do throw <| IO.userError "late"
  for input in [a.set! 1 0,a.set! 2 (l+2),a.set! (a.size-253) 255,
      a.set! (4+l.toNat+1) 0,worst,worst.set! 1 2] do
    let expected := play input direct 0
    let got := play input changed 0
    unless got.1 == expected.1 && got.2 ≤ expected.2+765 do
      throw <| IO.userError "equivalence"
    checks := checks+1
  IO.println s!"{l.toNat},{a.size},{checks},{saved},{loss},{cost},{target.2-3},767"

end GReuseStudy

def main : IO Unit := do
  IO.println "low,bytes,checks,template_gain,trace_loss,trace_total,late_loss,old_late_loss"
  for i in [:252] do GReuseStudy.trial (UInt8.ofNat i)
