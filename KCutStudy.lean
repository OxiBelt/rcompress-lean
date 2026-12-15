import RCompress.Formats.Container.ArchiveProfile

open RCompress RCompress.Container RCompress.Container.Stream Wire
namespace KCutStudy

def slow {σ α : Type} (d : Consumer σ α) (w : σ → Nat) (q : σ)
    (xs : Bytes) : IO (Nat × Nat × Nat) := do
  let mut m := 0
  let mut first := 0
  let mut live := 0
  for n in [:xs.length+1] do
    let some z := d.offer q (xs.take n) | continue
    live := live+1
    if w z > m then
      first := n
      m := w z
  unless m == Occupancy.peak d w q xs do throw <| IO.userError "prefix oracle"
  return (m,first,live)

def test (s : Brotli.Standard) (tag : String) (xs : Bytes) (cap : Nat) : IO Unit := do
  let old := (Extraction.driver {} s 2048).consumer cap
  let new := Packed.driver false {} s 2048 cap
  let (raw,r,l) ← slow old Pressure.raw (.header Frame.signature) xs
  let (packed,p,m) ← slow new Pressure.packet (.header Frame.signature) xs
  let reference := Extraction.decode {} s 2048 cap [xs]
  let delivered := Packed.decode false {} s 2048 cap [xs]
  unless raw == Pressure.old {} s 2048 cap xs && packed == Pressure.cost {} s 2048 cap xs &&
      reference == delivered do throw <| IO.userError "output"
  IO.println s!"{tag},{cap},{xs.length},{reference.isSome},{raw},{r},{l},{packed},{p},{m}"

def workloads : List (String × Bytes) :=
  let parts := (List.range 10).map fun i => Store.piece (List.replicate (i%5) (UInt8.ofNat i))
  let pad := [.padding 129]
  let front : Placement.Split := ⟨[],parts⟩
  let middle : Placement.Split := ⟨parts.take 5,parts.drop 5⟩
  let padded := Builder.emit {} (pad++parts++pad)
  let valid := Builder.emit {} parts
  [("empty",[]),("partial",Frame.signature),("plain",Store.compact {} [1,3,5]),
   ("before",(front.emit {}).getD []),("middle",(middle.emit {}).getD []),
   ("after",valid),("padded",padded),("early",Access.Examples.early 4),
   ("copy",Access.Examples.copiedWrong 4),("short",valid.dropLast),
   ("broken",valid.set 100 127),("pad-mismatch",padded.set 12 2),
   ("wide",Frame.signature++[4]++List.replicate 9 128),
   ("zero",Frame.signature++[4,0,0,0])]

end KCutStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "workload,cap,bytes,accepted,old,old_at,old_cuts,packed,packed_at,packed_cuts"
  for (label,data) in KCutStudy.workloads do
    for cap in [0,8,128,512] do KCutStudy.test s label data cap
