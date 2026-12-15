import RCompress.Cost.CompactColumnSpace
import RCompress.Experiments.SharpColumn

open RCompress LZ Wire Deflate Deflate.Describe
namespace DZBankStudy
open Number.Cache

def check (name : String) (b : Dynamic.Books) : IO Unit := do
  let bs := batches (Joint.input b)
  let mut slots : Std.HashSet Nat := {}
  let mut present := 0
  let mut tailProbes := 0
  let mut high := 0
  for r in [:8] do
    let table := Packed.bank bs r
    unless table.size == 64 do throw <| IO.userError "size"
    for s in [:8] do
      for d in [:8] do
        let key := table[8*s+d]!.toNat
        let f := column r s d (Joint.group bs 0)
        let u := recover key
        slots := slots.insert key
        unless u.index == key && u == summarize f do throw <| IO.userError "rank"
        if let some row := u.live then
          let probes := Stair.load row.slope 5 (Stair.rank row.tail)
          tailProbes := tailProbes + probes
          high := max high probes
        for l in [:8] do
          let hit := Packed.lookup table s d l
          unless hit == f l do throw <| IO.userError "lookup"
          if hit.isSome then present := present+1
  let fresh := Packed.bits b
  let old := Finite.All.bits b
  let some (v,[]) := Dynamic.readHeader .complete fresh | throw <| IO.userError "parse"
  unless fresh == old && v.literals == b.literals && v.distances == b.distances &&
      high ≤ 25 do throw <| IO.userError "reuse"
  IO.println s!"{name},{bs.length},{slots.size},{present},{tailProbes},{high},{fresh.length}"

end DZBankStudy

def main (args : List String) : IO Unit := do
  IO.println "case,runs,distinct,available,decode_tail,peak_tail,header"
  if args.isEmpty then
    DZBankStudy.check "attained" Number.Cache.Sharp.books
    DZBankStudy.check "peak" Finite.Test.exampleBook
    DZBankStudy.check "empty" (Training.train [])
    DZBankStudy.check "dense" Dynamic.dense
  else
    for f in args do
      let xs := (← IO.FS.readBinFile f).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      let name := (System.FilePath.mk f).fileName.getD f
      let raw := Describe.raw Number.Cache.Packed.coder ts
      unless raw == Describe.raw Finite.All.coder ts &&
          Gzip.decode xs.length (Gzip.wrap {} xs raw) == some xs do
        throw <| IO.userError "whole stream"
      DZBankStudy.check name (Training.train ts)
