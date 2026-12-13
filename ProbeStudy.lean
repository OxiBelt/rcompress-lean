import RCompress.Cost.ReadCycle
open RCompress LZ.Cuts

namespace ProbeStudy

def samples (h : Bytes) (alts : Missing → Bytes) :=
  [h,alts .before,alts .residual,alts .after]

/-- Recursive decision-tree oracle. A constant goal may stop. Every
    nontrivial partition tests all children with one less probe. -/
def enough (f : Bytes → Nat) (endAt : Bytes → Bytes) (hs : List Bytes) : Nat → Bool
  | 0 => ((hs.map (f ∘ endAt)).eraseDups.length ≤ 1)
  | k+1 =>
    ((hs.map (f ∘ endAt)).eraseDups.length ≤ 1) ||
    (List.range 16).any fun i =>
      let observations := (hs.map fun h => lookup f h i).eraseDups
      observations.length > 1 && observations.all fun y =>
        enough f endAt (hs.filter fun h => lookup f h i == y) k

def inspect (name : String) (f : Bytes → Nat) (xs : List Bytes) : IO Unit := do
  for (len,endAt,cost) in [(10,cycle,2),(15,goal,3)] do
    let some k := (List.range 4).find? (enough f endAt xs)
      | throw <| IO.userError "no decision tree"
    unless k == cost do throw <| IO.userError "depth"
    for (h,i) in xs.zipIdx do
      let answer := f (endAt h)
      IO.println s!"{name},{len},{k},{i},{lookup f h 5},{lookup f h 10},{lookup f h 15},{answer}"

end ProbeStudy

def main : IO Unit := do
  IO.println "checksum,length,min_reads,case,prefix5,prefix10,prefix15,result"
  ProbeStudy.inspect "crc" (fun h => (check h).toNat) (ProbeStudy.samples zeros crcAlt)
  ProbeStudy.inspect "adler" (fun h => Adler.value (sum h)) (ProbeStudy.samples original adlerAlt)
