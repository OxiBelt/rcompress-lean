import RCompress.Formats.Deflate.JointOverlap

open RCompress LZ LZ.Wave Joint Deflate Deflate.JointFixed

namespace FOverlapStudy

def test (w n : Nat) : IO Unit := do
  let ds := (List.range' 1 128).filter fun d => (d*7+d/5+n)%11 ≤ n%8
  let full := Buckets.select w ds
  let trimmed := Buckets.trim w (Buckets.build w ds)
  let costs := (Buckets.prices w ds).eraseDups
  let best := costs.filter (fun p => !costs.any (fun q =>
    q != p && q.1 ≤ p.1 && p.2 ≤ q.2))
  let actual := Buckets.prices w trimmed
  unless actual.length == best.length && actual.all best.contains &&
      trimmed.all full.contains do throw <| IO.userError "trim"
  let level := (Test.flat fixedPrice 10).order w 32768
  let exact := level.prune (ds.map (fun d => Token.copy d n))
  let realized := exact.map fun t => (rank t,slot w t)
  unless actual.length == exact.length && actual.all realized.contains do
    throw <| IO.userError "frontier"
  IO.println s!"{w},{n},{ds.length},{full.length},{trimmed.length},{best.length}"

end FOverlapStudy

def main : IO Unit := do
  IO.println "width,length,original,bank,trimmed,efficient"
  for w in [1,2,3,4,5,6,7,8,11,16,23,32,48,64,96,128] do
    for n in (List.range' 3 24)++[64,128,258] do FOverlapStudy.test w n
