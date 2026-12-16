import RCompress.Formats.Zstd.Joint.ResidualMaximum

open RCompress Zstd Zstd.Joined.Stored.Compact

def main : IO Unit := do
  IO.println "singleton,block_size,positions,first_peak,last_peak,peak_states,bits"
  for u in [false,true] do
    for n in [0,1,31,32,128,4095,4096,32768,65535,98304,131071,131072] do
      let mut first := 0
      let mut last := 0
      let mut peak := 0
      for i in [:n+1] do
        let k := countKeys u i (n-i)
        if peak < k then
          first := i
          peak := k
        if peak == k then last := i
      unless peak ≤ 87991892305289 && (n != 131072 || (first == 65535 && peak == 87991892305289)) do
        throw <| IO.userError "peak"
      IO.println s!"{u},{n},{n+1},{first},{last},{peak},{(peak-1).log2+1}"
