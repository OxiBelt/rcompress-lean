import RCompress.Formats.Deflate.JointPruning

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FPruneStudy

def test (w cap : Nat) : IO Unit := do
  let mut raw := 0
  let mut filtered := 0
  let mut maxCount := 0
  let mut requests := 0
  let mut widths := 0
  for d in [4,8,16,32,64,128] do
    let r := Request.full (List.replicate d 65) [65,65,65] 31 w cap
    let before := admitted r.work.restricted r.work.cap d
    let kept := keep r d 3
    unless kept.length ≤ min w cap && (kept.map (slot w)).eraseDups.length == kept.length do
      throw <| IO.userError "capacity"
    if 2*w-2 ≤ cap then
      unless kept.length ≤ 14 && (kept.map rank).eraseDups.length == kept.length do
        throw <| IO.userError "rank"
    requests := requests+1
    raw := raw+before.length-1
    filtered := filtered+kept.length
    maxCount := max maxCount kept.length
    widths := widths+(kept.map rank).eraseDups.length
  IO.println s!"{w},{cap},{requests},{raw},{filtered},{maxCount},{widths}"

end FPruneStudy

def main : IO Unit := do
  IO.println "width,history,requests,eligible_matches,kept,peak,distinct_bit_classes"
  for w in [1,2,3,4,5,7,8,12,16,24,32,48,64,128] do
    for c in [w,2*w-2,32768] do FPruneStudy.test w c
