import RCompress.Cost.EntryPeeks
import RCompress.Experiments.EntryMaximum

open RCompress Container Container.Access
namespace CProbeStudy

def arbitrary : IO Unit := do
  let mut total := 0
  let mut wins := 0
  for (w,h) in [(1,Extreme.tiny),(9,Extreme.full),(9,Extreme.tiny),(3,Extreme.full)] do
    let source := Extreme.wire w h
    for n in [:source.length+1] do
      let owner := ([13,91]++source++[0,0,0]).toArray
      let s := ((Region.entire owner).advance 2).initial n
      let answer := wide s
      unless answer.isSome == (n == source.length) && staged s == answer do
        throw <| IO.userError "extent"
      for width in [18,19,20,32,64,256,599,616,617] do
        unless retained width s == answer do throw <| IO.userError "reader"
        total := total+1
        if answer.isSome then wins := wins+1
  for bits in [:1024] do
    let mut data := #[]
    for j in [:10] do
      data := data.push (if bits.testBit j then 128 else 0)
    let s := Region.entire data
    unless wide s == staged s && staged s == retained 18 s do throw <| IO.userError "bad"
  IO.println s!"{total} width and prefix checks, {wins} complete, 1024 controls"

def sample : List (String × List Bytes) :=
  let x := Extreme.wire 1 Extreme.tiny
  let y := Extreme.wire 9 Extreme.full
  let z := Extreme.wire 6 Extreme.tiny
  [("tiny",List.replicate 256 x),("full",List.replicate 64 y),
   ("together",(List.replicate 64 [x,x,z,x,y]).flatten),
   ("padded",List.replicate 128 z),
   ("mixed",([2,3,5,7,9] : List Nat).flatMap fun w => [Extreme.wire w Extreme.full,x,z])]

def trial (name : String) (items : List Bytes) : IO Unit := do
  let a := items.flatten.toArray
  let mut values := #[]
  let mut base := 0
  for width in [18,19,20,24,32,64,128,256,512,589,596,600,602,605,610,615,617] do
    let mut s := Region.entire a
    let mut calls := 0
    let mut probes := 0
    for x in items do
      let n := x.length
      let some (r,used) := retained width s | throw <| IO.userError "list"
      unless used == n && staged s == some (r,n) && wide s == some (r,n) do
        throw <| IO.userError "cursor"
      let fee := bytesRead s width n
      unless charge s.count width n == fee do throw <| IO.userError "charge"
      if width == 18 then
        let some ((_,len),_) := s.probe lengths 18 | throw <| IO.userError "length"
        let original := min s.count 18+len
        unless fee ≤ original && original ≤ fee+16 do throw <| IO.userError "reuse"
        base := base+original
      probes := probes+fee
      calls := calls+1+(decide (width<n)).toNat
      s := s.advance n
    unless s.count == 0 && a.size ≤ probes do throw <| IO.userError "tail"
    values := values.push (width,calls,probes)
  for (w,c,p) in values do
    let keep := !values.any fun (_,i,j) => i ≤ c && j ≤ p && (i,j) != (c,p)
    IO.println s!"{name},{items.length},{a.size},{base},{w},{c},{p},{keep}"

end CProbeStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← CProbeStudy.arbitrary
  IO.println "case,items,bytes,staged,width,calls,retained,frontier"
  for (name,items) in CProbeStudy.sample do CProbeStudy.trial name items
