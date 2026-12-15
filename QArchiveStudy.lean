import RCompress.Formats.Container.FusedArchive

open RCompress RCompress.Container RCompress.Container.Stream Experiments.Box

namespace QArchiveStudy

def examples (p : Profile) : List (String × Bytes) :=
  let b := Access.Examples.key
  let swap (xs : Bytes) (isExtended : Bool) :=
    xs.set 4 (p.convention.encode isExtended)
  LayoutTests.files p ++
    [("raw-built",Store.complete p [0,128,127,1]),
     ("forward",Access.Examples.early (p.convention.encode true)),
     ("changed-copy",Access.Examples.copiedWrong (p.convention.encode true)),
     ("keep",swap (keepPair Experiments.Interrupt.five 10 2 3) false),
     ("sibling",swap (keepPair Experiments.Interrupt.five 10 2 3 true) true),
     ("dictionary",swap (rawRepeat [65,66,67,68] 120) true),
     ("checked",Builder.emit p (annotated b))]


def test (std : Brotli.Standard) (p : Profile) (key : Bool) (label : String)
    (xs : Bytes) : IO Unit := do
  let policy : Policy := {profile := p,key := if key then some Access.Examples.key else none}
  let target := extract policy std 4096 xs
  let mut visits := 0
  let mut tiny := 0
  let mut changed := 0
  let mut invalid := 0
  for i in [:xs.length+1] do
    let cuts := [[],xs.take i,[],xs.drop i,[]]
    let got := Fused.decode policy std 4096 full cuts
    unless got == Extraction.decode policy std 4096 full cuts && got.map Prod.fst == target do
      throw <| IO.userError "whole"
    let cap := i%32
    let limited := Fused.decode policy std 4096 cap cuts
    unless limited == Extraction.decode policy std 4096 cap cuts do
      throw <| IO.userError "cap"
    if limited.isSome then tiny := tiny+1
    if i < xs.length then
      let mut input := xs.modify i (· ^^^ 1)
      if i%7 == 0 then input := input.dropLast
      let pkts := [input.take i,input.drop i]
      let result := Fused.decode policy std 4096 full pkts
      unless result.map Prod.fst == extract policy std 4096 input &&
          result == Extraction.decode policy std 4096 full pkts do
        throw <| IO.userError "edit"
      changed := changed+1
      if result.isNone then invalid := invalid+1
    visits := visits+1
  let bytes := xs.map fun b => [b]
  unless Fused.decode policy std 4096 full bytes == Extraction.decode policy std 4096 full bytes do
    throw <| IO.userError "singletons"
  IO.println s!"{label},{p.convention == .ordering},{p.paddingAfterFooter},{key},{xs.length},{target.isSome},{visits},{tiny},{changed},{invalid}"

end QArchiveStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "case,ordering_bit,padding,key,bytes,accepted,cuts,capped_success,edits,edit_failed"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Profile := ⟨c,pad⟩
      for (label,data) in QArchiveStudy.examples p do
        for key in [false,true] do QArchiveStudy.test std p key label data
