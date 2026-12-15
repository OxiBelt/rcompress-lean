import RCompress.Formats.Container.PlacementVector

open RCompress RCompress.Container Placement Trade

namespace OVectorStudy

def stamps (zs : List Site) := zs.map fun a => (a.query,a.cost)

def orderedSites (a b : Site) := a.query < b.query && b.pos ≤ a.pos &&
  b.left ≤ a.left && a.right ≤ b.right &&
  b.cost.available+a.cost.bytes ≤ a.cost.available+b.cost.bytes

def test (name : String) (ps : List Piece) : IO Unit := do
  let xs := live ps
  let manual := (List.range (ps.length+1)).filterMap (fun i => observe {} (Batch.gap ps i))
  unless xs == manual && (xs.map Site.query).eraseDups.length == xs.length do
    throw <| IO.userError "coverage"
  let mut checks := 0
  for (a,i) in xs.zipIdx do
    unless a.cost.queue == max a.left a.right do throw <| IO.userError "inconsistent"
    for b in xs.drop (i+1) do
      unless orderedSites a b do throw <| IO.userError "inversion"
      checks := checks+1
  IO.println s!"{name},{ps.length},{xs.length},{checks},{(stamps xs).length}"

end OVectorStudy

def main : IO Unit := do
  IO.println "family,pieces,admitted,pair_checks,identifiers"
  for (name,vs) in Batch.Gaps.groups do OVectorStudy.test name vs
  for n in [1,8,16,32,64,128,256] do
    OVectorStudy.test s!"spaced-{n}" (Batch.Grid.Trials.input n 4)
