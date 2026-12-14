import RCompress.Cost.CaptureSpace
import RCompress.Formats.Zstd.NeedExamples
import RCompress.Formats.Zstd.LiteralEncode
import RCompress.Formats.Zstd.GroupSection

open RCompress Zstd Retarget

namespace ZCaptureStudy

def compare (p : Policy) (g : Goal) (k : Nat) (wire : Bytes) : IO Bool := do
  match Retarget.checked p g k wire, Fused.checked p g k wire with
  | none,none => return false
  | some x,some y =>
    unless x.request == y.request && x.original == y.original && x.keep == y.keep do
      throw <| IO.userError "plan"
    return true
  | _,_ => throw <| IO.userError "acceptance"

def mixed (good : Bool) (offset : Nat) : Bytes :=
  let h := { plainHeader with desc := { plainHeader.desc with checksum := true } }
  let a := [65,66,67]
  let lit := Literals.store [68]
  let seqs := Group.pack [⟨1,offset,13⟩,⟨0,4,7⟩]
  let b := Block.mk true 2 (lit.length+seqs.length) (lit ++ seqs)
  let out := a ++ [68] ++ List.replicate 20 68
  h.bytes ++ (Block.mk false 0 3 a).bytes ++ b.bytes ++
    Wire.little 4 (XXH.checksum out + if good then 0 else 1)

def grid : IO Unit := do
  let mut attempted := 0
  let mut hits := 0
  for wire in [mixed true 1,mixed true 4,mixed true 11,mixed false 1,
      plainHeader.bytes ++ Projection.noBook.bytes,encodePlain [1,2,3],
      encodePlain (List.replicate 77 22)] do
    for i in [:wire.length+1] do
      for rule in [WindowRule.rfc,.inclusive] do
        for want in [some WindowRule.rfc,some .inclusive,none] do
          for k in [0,3,23,24,76,77] do
            attempted := attempted+1
            if ← compare { http with rule } ⟨131072,want⟩ k (wire.take i) then hits := hits+1
  unless (Fused.checked http ⟨httpMax,none⟩ 24 (mixed true 1)).isSome do
    throw <| IO.userError "missing valid sequence"
  IO.println s!"{attempted} queries, {hits} accepted"

def corpus (file : String) : IO Unit := do
  let name := (System.FilePath.mk file).fileName.getD file
  let n := (← IO.FS.readBinFile file).size
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (z,_) := separate wire | throw <| IO.userError "frame"
    let some state := Fused.walk (SplitReplay.source http z.header emptyDictionary) noTracks
        (LZ.Ring.create 0) n Fused.empty z.blocks | throw <| IO.userError "walk"
    unless state.position == n && state.digest.tail.length ≤ 31 &&
        state.digest.length == n && (← compare http ⟨httpMax,none⟩ n wire) &&
        !(← compare http ⟨httpMax,none⟩ (n-1) wire) do throw <| IO.userError "credit"
    let mut ring := LZ.Ring.create 0
    let mut old := noTracks
    let mut acc := Fused.empty
    let mut peak := 0
    let mut sections := 0
    let mut calls := 0
    let src := SplitReplay.source http z.header emptyDictionary
    for b in z.blocks do
      if b.kind == 2 then
        sections := sections+1
        let some (_,raw) := Projection.skipPool b.payload | throw <| IO.userError "literal header"
        let some (amount,_) := Seq.readAmount raw | throw <| IO.userError "sequences"
        calls := calls+amount
      let some (a,t,r) := Fused.step src old ring acc.position (n-acc.position) b
        | throw <| IO.userError "partial"
      let current := ring.cells.size + a.size + acc.digest.tail.length
      unless current ≤ min z.header.window acc.position +
          min (n-acc.position) (blockLimit z.header.window)+31 do
        throw <| IO.userError "space"
      peak := max peak current
      acc := Fused.advance acc b a r
      old := t
      if !b.last then ring := ring.bulk src.ceiling a
    unless acc.digest == state.digest && acc.need == state.need && acc.outer == state.outer do
      throw <| IO.userError "accumulator"
    IO.println s!"{name},{mode},{n},{z.header.checksum},{z.blocks.length},{sections},{calls},{peak},{ring.cells.size},{acc.digest.tail.length}"
    (← IO.getStdout).flush

end ZCaptureStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZCaptureStudy.grid
  IO.println "file,mode,output,checksum,blocks,sections,sequences,peak,ring,tail"
  for arg in args do ZCaptureStudy.corpus arg
