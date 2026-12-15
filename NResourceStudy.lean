import RCompress.Formats.Container.ResourceTransfer

open RCompress RCompress.Container Experiments.Box
namespace NResourceStudy

def key := Highway.packet ((List.range 32).map UInt8.ofNat)

def cs (hidden wrong : Bool) : List Content :=
  let mark := Highway.digest key [1,2,3]
  let digest := if wrong then mark.modify 0 (· ^^^ 1) else mark
  let fields := Metadata.put [named "index",custom [81]]
  [⟨5,⟨.metadata,.raw⟩,fields⟩,
   ⟨24,⟨.data .first ⟨hidden,none⟩,.br 1⟩,[1]⟩,
   ⟨31,⟨.data .middle plainFlags,.keep 1⟩,[2]⟩,
   ⟨48,⟨.data .last ⟨false,some digest⟩,.keep 1⟩,[3]⟩,
   ⟨96,⟨.repeated false,.raw⟩,fields⟩,⟨122,Store.header,[4]⟩]

def run (cut w : Nat) (hidden wrong : Bool) : IO Unit := do
  let f := Transport.shift cut w
  let xs := cs hidden wrong
  let mut accepted := 0
  let mut openParts := 0
  let mut combined := 0
  for i in [:xs.length+1] do
    let input := xs.take i
    let old := input.foldlM (Collection.add (some key)) {}
    let new := (input.map (Transport.content f)).foldlM (Collection.add (some key)) {}
    unless new == old.map (Transport.collected f) do throw <| IO.userError "collection"
    let some x := new | continue
    let some y := old | throw <| IO.userError "reference"
    unless x.visible == y.visible && x.volume == y.volume && Repeats.ready x == Repeats.ready y &&
        Repeats.consistent x == Repeats.consistent y do throw <| IO.userError "charges"
    accepted := accepted+1
    if x.active.isSome then openParts := openParts+1
    if x.bank.resources.any (fun r => r.start == f 24 && r.stop == f 48) then
      combined := combined+1
  unless accepted == (if wrong then 4 else 7) do throw <| IO.userError "checksum"
  IO.println s!"{cut},{w},{hidden},{wrong},{accepted},{openParts},{combined},{f 24},{f 48}"

end NResourceStudy

def main : IO Unit := do
  IO.println "cut,width,hidden,bad_hash,valid_prefixes,open_parts,joined_prefixes,resource_start,resource_end"
  for cut in [0,6,24,25,31,48,49,97,123] do
    for w in [1,17,16384] do
      for h in [false,true] do
        for bad in [false,true] do NResourceStudy.run cut w h bad
