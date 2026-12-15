import RCompress.Formats.Gzip.CReachModel

open RCompress Gzip Gzip.Resume.Language

def main : IO Unit := do
  let mut base := 0
  IO.println "class,prefixes,completions,earliest,latest"
  for (n,k) in sizesByClass.zipIdx do
    let probes := min 257 n
    let completions := min probes 11
    let mut first := 20
    let mut last := 0
    for j in [:probes] do
      let i := base+(n-1)*j/(probes-1)
      let x := codebook.unrank i
      let a := prefixFor x
      let (.need s,[]) := reader.feed reader.start a | throw <| IO.userError "reached"
      unless freeze s == i && a.length ≤ 13 && (readHeader a).isNone do
        throw <| IO.userError "state"
      first := min first a.length
      last := max last a.length
    for j in [:completions] do
      let x := codebook.unrank (base+(n-1)*j/(completions-1))
      let full := prefixFor x ++ finishWith x
      let tail : Bytes := [42,31,139,87]
      unless ((readHeader (full ++ tail)).map Prod.snd) == some tail &&
          (readHeader full.dropLast).isNone do throw <| IO.userError "completion"
    IO.println s!"{k},{probes},{completions},{first},{last}"
    base := base+n
