import RCompress.Formats.Container.PacketExecution

import RCompress.Experiments.DirectoryInputs

open RCompress RCompress.Container RCompress.Container.Stream Experiments.Box

namespace LExecStudy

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
  let budget := 4096
  let target := extract policy std budget xs
  let mut count := 0
  let mut small := 0
  let mut slack := 0
  for i in [0:xs.length+1] do
    let parts := [xs.take i,[],xs.drop i]
    let out := Extraction.decode policy std budget full parts
    unless out.map Prod.fst == target do throw <| IO.userError s!"cut {label}/{i}"
    if let some (a,j) := out then
      unless j ≤ budget && a.volume+j ≤ budget do throw <| IO.userError "credit"
      slack := j
    let limited := (Extraction.decode policy std budget 8 parts).map Prod.fst
    let approved := (Frame.parse xs).any (Sink.allowed 8)
    unless limited == (if approved then target else none) do throw <| IO.userError "cap"
    if limited.isSome then small := small+1
    count := count+1
  unless Extraction.archive policy std budget (xs.map (fun b => [b])) == target do
    throw <| IO.userError "singleton"
  IO.println s!"{label},{p.convention == .ordering},{p.paddingAfterFooter},{key},{xs.length},{target.isSome},{slack},{count},{small}"

end LExecStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "case,ordering_bit,allow_padding,key,bytes,accepted,remaining,cuts,cap8_accepted_cuts"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Profile := ⟨c,pad⟩
      for (label,xs) in LExecStudy.examples p do
        for key in [false,true] do LExecStudy.test std p key label xs
