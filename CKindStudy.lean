import RCompress.Formats.Gzip.HeaderNumbering

open RCompress Wire Gzip.Resume.Language

namespace CKindStudy

def test (i : Nat) : IO Unit := do
  let x := thaw i
  unless freeze x == i do throw <| IO.userError "roundtrip"
  let ys : Bytes := match x with
    | .method => magicWord 2
    | .first => magicWord 0
    | .second => magicWord 1
    | .flags => magicWord 3
    | .last b => [b]
    | .data q => q.probe
  let suffix : Bytes := [13,87,234]
  unless reader.fromState (.need x) (ys++suffix) == some ((),suffix) &&
      (reader.fromState (.need x) ys.dropLast).isNone do
    throw <| IO.userError "completion"

end CKindStudy

def main : IO Unit := do
  let mut base := 0
  IO.println "class,probes,inverse,paired"
  for (size,id) in sizesByClass.zipIdx do
    let samples := min 2049 size
    for j in [:samples] do
      let i := base+(size-1)*j/(samples-1)
      unless freeze (thaw i) == i do throw <| IO.userError "number"
    let probes := min size 17
    for j in [:probes] do CKindStudy.test (base+(size-1)*j/(probes-1))
    IO.println s!"{id},{probes},{samples},{probes*2}"
    base := base+size
