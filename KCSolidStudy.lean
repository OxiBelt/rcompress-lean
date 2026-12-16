import RCompress.Formats.Deflate.Coupled.UniformSupport

open RCompress Deflate Deflate.Dynamic PrefixCode

def main : IO Unit := do
  IO.println "width,active,first,used,fits,complete,within_quota"
  for w in [1:16] do
    for b in [2:34] do
      let xs := List.replicate (257-b) 0 ++ List.replicate b w
      let fit := decide (Fits xs 15)
      let full := decide (Accepted .complete xs)
      unless (fit && full) == (b == 2^w) && (!fit || !full || b > 25 || 241 ≤ 257-b) do
        throw <| IO.userError "single"
      IO.println s!"{w},{b},{257-b},{used xs 15},{fit},{full},{decide (b ≤ 25)}"
