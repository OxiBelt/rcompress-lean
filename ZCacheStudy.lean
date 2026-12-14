import RCompress.Cost.ProfileCost
import RCompress.Prefix.ProfileDirect

open RCompress PrefixCode Threshold Zstd.Huffman

namespace ZCacheStudy

def trace (table : Cache.Cache) (b total i : Nat) : IO (Nat × Nat) := do
  let xs := Cache.extract table 10 1 b i
  let widths := Threshold.realize xs
  let reads := Cache.reads table 10 1 b i
  unless xs.length == 10 && xs.sum ≤ b && Threshold.profile widths == xs &&
      Cache.save table b widths == i && reads ≤ 80 &&
      Cache.load table b total i == some (Threshold.row widths) do
    throw <| IO.userError s!"mismatch {b} {i}"
  if i < 4 || i+4 ≥ total then
    let header := Dyadic.send (Training.spell widths (Training.top widths))
    let some (book,[]) := readBook header | throw <| IO.userError "header"
    unless book.widths == widths do throw <| IO.userError "different weights"
  return (reads,(xs.filter (· != 0)).length)

def survey (table : Cache.Cache) (b total n : Nat) : IO Unit := do
  let mut histogram := Array.replicate 81 0
  let mut saved := 0
  let mut low := 80
  let mut high := 0
  let mut work := 0
  for j in [:n+8] do
    let i := if j < 4 then j else if j < 8 then total-1-(j-4)
      else (j-7)*total/(n+1)
    let (reads,queries) ← trace table b total i
    low := min low reads
    high := max high reads
    histogram := histogram.modify reads (· + 1)
    saved := saved+queries
    work := work+reads
  unless (Cache.load table b total total).isNone do throw <| IO.userError "spare"
  for reads in [low:high+1] do
    let m := histogram[reads]!
    if m > 0 then IO.println s!"{b},{total},{n+8},{saved},{work},{reads},{m}"

end ZCacheStudy

def main : IO Unit := do
  let shared := Cache.build 10
  unless Cache.cells shared == 2550 do throw <| IO.userError "cache"
  IO.println "budget,total,queries,rank_reads,unrank_reads,probes,frequency"
  ZCacheStudy.survey shared 127 3105072736 10000
  ZCacheStudy.survey shared 254 Enumerate.classes 10000
