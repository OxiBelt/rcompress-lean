import RCompress.Formats.Deflate.DPenaltyModel

open RCompress Deflate Deflate.Describe Deflate.Describe.Pulse Deflate.Describe.Pulse.JointKey

namespace DPenaltyStudy
open Bucket.Bill

def targets (p : Nat) :=
  let charges := values.flatMap fun w => (Bank.prices false).map (· * (p + slots w))
  let cuts := (charges ++ (Zero.prices 17).map (· * p)).eraseDups
  cuts.filter (fun t => 5*p ≤ t && t ≤ 11*p)

def search (hi : Nat) : IO Unit := do
  let mut count := 0
  let mut bestT := reward
  let mut bestP := Bucket.Bill.price
  let mut best := 100000000
  for p in [1:hi+1:29] do
    for t in targets p do
      let value := approximate p t
      count := count+1
      if value * bestT < best * t then
        best := value
        bestT := t
        bestP := p
  unless count > 0 && best / bestT ≥ 70 && bestT ≤ 18*bestP do
    throw <| IO.userError "price"
  IO.println s!"{hi},{count},{bestP},{bestT},{best},{best/bestT},{best%bestT}"

end DPenaltyStudy

def main : IO Unit := do
  IO.println "limit,queries,price,reward,total,estimate,remainder"
  for hi in [256,512,1024,2048,4096,8192,16384,32768] do DPenaltyStudy.search hi
