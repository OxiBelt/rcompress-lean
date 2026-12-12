import Checks.Common

namespace Checks
open RCompress Container Experiments.Box

def sourceChecks : IO Unit := do
  let key := Highway.packet ((List.range 32).map UInt8.ofNat)
  let digest := Highway.digest key [1,2,3]
  let p : Policy := {key := some key,external := fun _ => some [1,2,3]}
  let a : Content := ⟨5,⟨.data .first hiddenFlags,.raw⟩,[1]⟩
  let b : Content := ⟨11,⟨.data .middle plainFlags,.raw⟩,[2]⟩
  let c : Content := ⟨16,⟨.data .last ⟨false,some digest⟩,.raw⟩,[3]⟩
  let consumer := Kind.data .whole plainFlags
  let d : Content := ⟨20,⟨consumer,.raw⟩,[42]⟩
  let some short := Collection.process p.key {} [a,b] | throw <| IO.userError "fragment"
  verify "unfinished" (!Repeats.ready short && short.bank.resources.isEmpty)
  verify "pending pointer" ((readRef p short.bank consumer 16 ⟨false,.resource 5⟩).isNone)
  verify "individual partial" (readRef p short.bank consumer 16 ⟨false,.chunk 11⟩ == some [2])
  verify "partial serialized" ((readRef p short.bank consumer 16 ⟨true,.chunk 11⟩).isNone)
  let some f := Collection.process p.key short [c,d] | throw <| IO.userError "complete"
  verify "hidden resource counting" (f.ready && f.visible == [[42]] && f.volume == 4)
  verify "history" (f.bank.chunks == [d,c,b,a])
  verify "full resource" (readRef p f.bank consumer 24 ⟨false,.resource 5⟩ == some [1,2,3])
  verify "completion after request" ((readRef p f.bank consumer 16 ⟨false,.resource 5⟩).isNone)
  verify "wrong partial pointer" ((readRef p f.bank consumer 24 ⟨false,.resource 11⟩).isNone)
  verify "hash resource" (readRef p f.bank consumer 24 ⟨false,.hash digest⟩ == some [1,2,3])
  verify "bad hash" ((readRef p f.bank consumer 24 ⟨false,.hash (List.replicate 32 0)⟩).isNone)
  verify "hash required" ((Collection.process none {} [a,b,c]).isNone)
  verify "last chunk alone insufficient" ((Collection.process p.key {} [a,c]).isNone)
  let repeatKind := Kind.repeated false
  verify "repeat disallows data" ((readRef p f.bank repeatKind 24 ⟨false,.chunk 5⟩).isNone)
  verify "repeat disallows resource" ((readRef p f.bank repeatKind 24 ⟨false,.resource 20⟩).isNone)
  let prev : Content := ⟨24,⟨repeatKind,.raw⟩,[65,66,0]⟩
  let some g := f.add p.key prev | throw <| IO.userError "repeat source"
  verify "backward repeat ok" (readRef p g.bank repeatKind 25 ⟨false,.chunk 24⟩ == some prev.plain)
  verify "self-reference" ((readRef p g.bank repeatKind 24 ⟨false,.chunk 24⟩).isNone)
  let dict := Shared.File.mk [10,11] {}
  let supply : Content := ⟨30,⟨.data .whole hiddenFlags,.raw⟩,dict.put⟩
  let some h := g.add p.key supply | throw <| IO.userError "serialized source"
  let table : Container.Ref := ⟨true,.resource 30⟩
  let one : Container.Ref := ⟨false,.chunk 5⟩
  let two : Container.Ref := ⟨false,.resource 20⟩
  let mixed := [one,table,two]
  let normal := Assembly.get p h.bank consumer 40
  let reverse := Assembly.get {p with reversePrefixes := true} h.bank consumer 40
  verify "reference order" ((normal mixed).map Shared.File.lz == some [1,10,11,42])
  verify "reverse order" ((reverse mixed).map Shared.File.lz == some [42,10,11,1])
  verify "serialized cap" ((normal [table,table]).isNone)
  verify "embedded prefix displaces one" ((normal (table::List.replicate 15 two)).isNone)
  verify "combined prefix cap" ((normal (table::List.replicate 14 two)).isSome)
  verify "serialized single" ((normal [⟨true,.chunk 30⟩]) == some dict)
  verify "single profile" ((Assembly.get {p with forbidSingleSerialized := true}
    h.bank consumer 40 [⟨true,.chunk 30⟩]).isNone)
  IO.println "Resource assembly, hashes, pointer causality and dictionary limits passed"

open RCompress.Container.Repeats in
def repeats : IO Unit := do
  let x := named "one"
  let y := named "two"
  let z := custom [0]
  let w := custom [1,2]
  let originals : List Record := [⟨false,[x,z,w]⟩,⟨true,[z]⟩,⟨false,[y]⟩]
  verify "repeat optional" (fast originals [])
  verify "skip all" (fast originals [⟨false,[]⟩,⟨true,[]⟩,⟨false,[]⟩])
  verify "repeat id only" (fast originals [⟨false,[x]⟩,⟨true,[]⟩,⟨false,[y]⟩])
  verify "repeat AB" (fast originals [⟨false,[w,z]⟩,⟨true,[z]⟩,⟨false,[]⟩])
  verify "duplicate partially missing" (!fast originals [⟨false,[w]⟩,⟨true,[z]⟩,⟨false,[]⟩])
  verify "inconsistent copies" (!fast originals [⟨false,[x]⟩,⟨true,[]⟩,⟨false,[]⟩])
  verify "wrong role" (!fast originals [⟨false,[x]⟩,⟨false,[]⟩,⟨false,[y]⟩])
  verify "wrong data" (!fast originals [⟨false,[y]⟩,⟨true,[]⟩,⟨false,[y]⟩])
  verify "lost repeat" (!fast originals [⟨false,[x]⟩])
  let full := Repeats.allLabels
  let all : List Record := [⟨false,full⟩]
  for k in [:678] do
    let tag := (witness k).code
    verify "slot round trip" (slot tag == k && maskChoice all tag)
  let mut total := 0
  for n in [:128] do
    let sample := (full.take 7).filter fun f => n.testBit (slot f.code)
    for m in [:128] do
      let other := (full.take 7).filter fun f => m.testBit (slot f.code)
      let a : List Record := [⟨false,sample⟩]
      let b : List Record := [⟨false,other⟩]
      verify "mask equality" (fast a b == Repeats.check a b)
      verify "mask acceptance" (fast a b == decide (n &&& m = m))
      total := total+1
  IO.println s!"checked {total} metadata policy pairs and 678 label slots"

end Checks
