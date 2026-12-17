import RCompress.Formats.Brotli.Snapshots.PairCount

namespace Experiments.MICountStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "length,shift,ferment,pairs,distinctBranches,allTags,unclipped,excessTag,excessClip"
  for n in [:10] do
    for a in [:4] do
      for b in [:3] do
        let q := (a,b)
        let h := Snapshots.mass (n+1) q
        let v := ((Snapshots.edges n q).map (Snapshots.mass n)).sum
        let tags := (Joint.alphabet.map (child n q)).map (Snapshots.mass n)
        let raw := (Joint.alphabet.map (jump q)).eraseDups
        let alternative := (raw.map (Snapshots.mass n)).sum
        unless 0 < h && Snapshots.mass n q ≤ h && v == h && h ≤ tags.sum &&
            h ≤ alternative do throw <| IO.userError "branch count"
        IO.println s!"{n+1},{a},{b},{h},{v},{tags.sum},{alternative},{tags.sum-h},{alternative-h}"

end Experiments.MICountStudy
