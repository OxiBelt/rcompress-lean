import RCompress.Formats.Deflate.JointSaturation

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FSatStudy

def test (w cap : Nat) : IO Unit := do
  let cert := Test.flat fixedPrice 10
  let mut cases := 0
  let mut wrong := 0
  let mut unsound := 0
  let mut missed := 0
  let size := min cap (2*w)
  for d in [1:size+1] do
    for e in [1:size+1] do
      let low := decide (min w e ≤ min w d)
      let order := low && distance d ≤ distance e
      for n in [3,4,w,w+1,2*w,258] do
        let real := Direct.Shape.check w cap n d e
        let keep := cert.usable w cap (.copy d n) (.copy e n)
        if real != low then wrong := wrong+1
        if keep && !order then missed := missed+1
        if !keep && order then unsound := unsound+1
        cases := cases+1
  unless (wrong == 0) == decide (2*w-2 ≤ cap) &&
      (2*w-2 > cap || (unsound == 0 && missed == 0)) do throw <| IO.userError "threshold"
  IO.println s!"{w},{cap},{cases},{wrong},{unsound},{missed}"

end FSatStudy

def main : IO Unit := do
  IO.println "width,cap,comparisons,scheduling_errors,unsound_fixed,missed_fixed"
  for w in [3,4,5,6,7,8,12,16,24,32] do
    for cap in [w,2*w-3,2*w-2,2*w,32768] do FSatStudy.test w cap
