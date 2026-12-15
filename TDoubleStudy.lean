import RCompress.Formats.Container.TileDoubling

open RCompress RCompress.Container Tiles Tiles.Density

def main : IO Unit := do
  IO.println "start,end,cases,one_byte_steps,digit_steps,peak_coefficient_bits,peak_count_bits"
  for (lo,hi) in [(0,255),(256,511),(512,1023),(1024,2047),(2048,4095),
      (8192,8195),(16384,16387),(65536,65539),(262144,262147)] do
    let mut slow := 0
    let mut fast := 0
    let mut widest := 0
    let mut maxCount := 0
    let mut w := roll base lo
    for n in [lo:hi+1] do
      let (r,steps) := ladder Row.one Row.digit n
      unless r.total == w.here && r.step.total == w.one && r.step.step.total == w.two &&
          r.step.step.step.total == w.three && steps == (if n == 0 then 0 else n.log2+1) do
        throw <| IO.userError "shift"
      for a in [r.a,r.b,r.c,r.d] do
        widest := max widest (if a == 0 then 0 else a.log2+1)
      maxCount := max maxCount (r.total.log2+1)
      slow := slow+n
      fast := fast+steps
      w := w.step
    IO.println s!"{lo},{hi},{hi+1-lo},{slow},{fast},{widest},{maxCount}"
