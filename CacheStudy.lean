import RCompress.StudyBase

open RCompress Wire Brotli Brotli.Encode
namespace Trace

def aliasOracle : IO Unit := do
  let mut visited := 0
  let mut hits := Array.replicate 5 0
  for a in [1:9] do
    for b in [1:9] do
      for c in [1:9] do
        for d in [1:9] do
          let r := Recent.mk a b c d
          for dist in [1:13] do
            let old := (List.range 16).filter (fun i => r.short i == dist)
            let direct := (aliasCodes r dist).mergeSort
            unless old == direct && direct.length ≤ 4 do throw <| IO.userError "alias coverage"
            let offered := copyMenu {} r [] dist 3
            let hidden := if dist == a then 1 else 0
            if offered.length != old.length+hidden+1 then throw <| IO.userError "copy menu"
            hits := hits.modify old.length (·+1)
            visited := visited+1
  IO.println s!"{visited} targets, recent counts {hits}"

def paths (n pattern : Nat) : List Phrase := Id.run do
  let mut latest := 4
  let mut ps := []
  for i in [:n] do
    if pattern.testBit i then latest := latest+1
    ps := Phrase.back [] latest 2 :: ps
  return ps.reverse

def stateOracle : IO Unit := do
  let mut used := Array.replicate 24 0
  let mut full := 0
  let mut peak := 0
  let mut visited := 0
  for n in [:11] do
    for pattern in [:2^n] do
      let ps := paths n pattern
      let index := ps.foldl Cache.fast (Cache.initial {})
      let options := (Cache.row index.allowed).selected
      let sets := options.map (Cache.view index.base)
      let expected := Cache.endings {} ps
      unless sets.all (fun r => expected.contains r) && expected.all (fun r => sets.contains r) do
        throw <| IO.userError "lost history"
      used := used.modify index.allowed.rank.val (·+1)
      visited := visited+1
      full := full+expected.length
      peak := max peak options.length
  unless used.all (· > 0) && peak == 8 do throw <| IO.userError "frontier"
  IO.println s!"{visited} branch patterns, {full} raw histories, 24 shapes, peak {peak}"

structure Work where
  base : Cache.Live := Cache.initial {}
  slots : Nat := 0
  copies : Nat := 0
  choices : Nat := 0
  high : Nat := 0
  equal : Nat := 0

def observe (work : Work) (part : Phrase) : Work :=
  let slots := (Cache.row work.base.allowed).selected
  let cost := (slots.map (fun i => (options {} (Cache.view work.base.base i) part).length)).sum
  let (k,e) := match part with
    | .tail _ => (0,0)
    | .back _ d _ => (1,(d == work.base.base.last).toNat)
  ⟨Cache.fast work.base part,work.slots+slots.length,work.copies+k,work.choices+cost,
    max work.high slots.length,work.equal+e⟩

def columns := "file,minimum,depth,copies,equal,slots,peak,choices,implicit,short,numeric,initialBytes,nearBytes,initialExtras,nearExtras,oldTrees,nearTrees,oldWords,nearWords"

def inspect (name : String) (a : Bytes) (minimum depth : Nat) : IO Unit := do
  let ps := phrases ((greedy 22 minimum 65536 depth).tokens a)
  let stats := ps.foldl observe {}
  let base := direct {} ps
  let alt := nearest {} {} ps
  let some original := train .sweep {} base | throw <| IO.userError "base plan"
  let some new := train .sweep {} alt | throw <| IO.userError "alias plan"
  let n := a.length
  let first := sizeBytes 22 {} n original base
  let second := sizeBytes 22 {} n new alt
  let initial := suffix (Config.params {}) base
  let after := suffix (Config.params {}) alt
  let hidden := (alt.filter Packet.implicitDistance).length
  let short := ((distEvents alt).filter (· < 16)).length
  let numeric := ((distEvents alt).filter (· ≥ 16)).length
  let headers := fun p : Plan => p.commands.book.bits.length + p.distances.book.bits.length
  let words := fun p : Plan => p.commands.data + p.distances.data
  let encoded := Packed.write 22 {} n new.books alt
  unless encoded.length == second && stats.copies == hidden+short+numeric &&
      stats.slots ≤ 8*ps.length && stats.choices ≤ 6*stats.slots+34*stats.high &&
      original.literals.total == new.literals.total do throw <| IO.userError "accounting"
  IO.println s!"{name},{minimum},{depth},{stats.copies},{stats.equal},{stats.slots},{stats.high},{stats.choices},{hidden},{short},{numeric},{first},{second},{initial},{after},{headers original},{headers new},{words original},{words new}"

def corpus (file : String) : IO Unit := do
  let bytes := (← IO.FS.readBinFile file).toList
  let name := (System.FilePath.mk file).fileName.getD file
  IO.println columns
  for min in [3,4] do
    for depth in [1,8,32] do inspect name bytes min depth

end Trace

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Trace.aliasOracle;Trace.stateOracle
  | [file] => Trace.corpus file
  | _ => throw <| IO.userError "CacheStudy --oracle | file"
