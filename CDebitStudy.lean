import RCompress.Cost.EntryStop
import RCompress.Experiments.EntryMaximum
import RCompress.Formats.Container.Store

open RCompress Container Container.Access Wire
namespace CDebitStudy

def record (n : Nat) : Bytes :=
  (Entry.mk 5 (Varint.put (3+n)++[2,0,0])).put

def oracle (xs : Bytes) (k : Nat) : Option Nat := do
  let items ← ByteGrammar.series Entry.parser xs
  let rs ← loop [] items
  if volume rs ≤ k then some (k-volume rs) else none

def test : IO Unit := do
  let source := ([0,1,127,128,1024] : List Nat).flatMap record
  let mut inputs := (List.range (source.length+1)).map (fun i => source.take i)
  for i in [:source.length] do
    for j in [:8] do inputs := source.modify i (· ^^^ (1 <<< UInt8.ofNat j))::inputs
  let max := Extreme.wire 9 Extreme.full
  inputs := inputs++[max,max.dropLast,max++record 0,record 1++max]
  let mut tests := 0
  let mut ok := 0
  let mut early := 0
  for xs in inputs do
    let s := Region.entire xs.toArray
    for k in [0,1,127,128,256,1280,2^62,2^63] do
      let expected := oracle xs k
      for w in [0,18,24,32,616,617,10000] do
        let answer := debit w s k
        let count := calls w s k
        unless answer == expected && count ≤ (xs.length+4)/5 do
          throw <| IO.userError "debit"
        if answer.isSome then ok := ok+1
        if count < (xs.length+4)/5 then early := early+1
        tests := tests+1
  IO.println s!"{tests} checks, {ok} successful, {early} below attempt bound"

def exampleAt (n : Nat) (i : Nat) : IO Unit := do
  let small := record 0
  let xs := (List.replicate i small).flatten++record 17++(List.replicate (n-1-i) small).flatten
  let s := Region.entire xs.toArray
  for k in [16,17] do
    let before := calls 18 s k
    let after := calls 617 s k
    let count := if k == 16 then i+1 else n
    unless before == count && after == count && (debit 18 s k).isSome == (17 ≤ k) do
      throw <| IO.userError "stop"
    IO.println s!"{n},{i},{k},{xs.length},{count}"

end CDebitStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← CDebitStudy.test
  IO.println "entries,position,credit,bytes,visited"
  for n in [2,16,256,4096] do
    for i in [0,n/2,n-1].eraseDups do CDebitStudy.exampleAt n i
