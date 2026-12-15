import RCompress.Formats.Gzip.GIntervalModel

open RCompress Wire.Observation Gzip Gzip.Subfields

namespace GIntervalStudy

def locations (n bits : Nat) := (List.range n).filter bits.testBit

def mask (xs : List Nat) : Nat :=
  xs.foldl (fun n i => n ||| (1 <<< i)) 0

def oracle : IO Unit := do
  let mut checks := 0
  let mut pairs := 0
  for n in [:10] do
    for w in [1:7] do
      let candidates := (List.range (2^n)).map fun b =>
        let starts := locations n b
        (mask (reads w starts),starts.length)
      for target in [:2^n] do
        let mut fee := n+1
        for (covered,p) in candidates do
          if covered &&& target == target then fee := min fee p
          pairs := pairs+1
        let answer := pull w 0 (locations n target)
        unless answer.length == fee && mask (reads w answer) &&& target == target do
          throw <| IO.userError "cover"
        checks := checks+1
  IO.println s!"{checks} demand sets with widths, {pairs} comparisons"

def report (name : String) (xs : List Subfield) : IO Unit := do
  let a := (bytes xs).toArray
  let mut rows := #[]
  for w in [1,2,3,4,7,8,12,16,24,32,48,64,128] do
    let some k := Meter.price w a | throw <| IO.userError "meter"
    unless 4*xs.length ≤ k*w && k ≤ 4*xs.length do throw <| IO.userError "limits"
    rows := rows.push (w,k,k*w)
  for (w,k,n) in rows do
    let dominated := rows.any fun (_,j,m) => j ≤ k && m ≤ n && (j,m) != (k,n)
    IO.println s!"{name},{xs.length},{a.size},{w},{k},{n},{!dominated}"

end GIntervalStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← GIntervalStudy.oracle
  IO.println "layout,records,region,width,requests,charged,frontier"
  for (name,xs) in layouts do GIntervalStudy.report name xs
