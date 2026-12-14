import RCompress.Algorithms.BlockBypass
import RCompress.Experiments.CompactBlocks
import RCompress.Cost.ProjectionLimit

open RCompress Zstd Zstd.Compact
namespace ZBypassStudy

def probe (p : Seq.Count.Rule) (b : Block) : IO (Nat × Nat) := do
  let data := ([17,0,41]++b.payload++[128,1,0,255]).toArray
  let estimate := indexed p data b.kind 3 b.payload.length
  let dst := patch p b
  if dst != bypass p b || estimate+dst.bytes.length != b.bytes.length ||
      (estimate == 0) != (b == dst) then
    throw <| IO.userError "mismatch"
  if b.kind != 2 then return (estimate,0)
  let hdr := range data 3 b.size 0 5
  let tail := match Literals.Short.note hdr with
    | none => []
    | some (h,d) =>
      if d+h.packed ≤ b.size then range data 3 b.size (d+h.packed) 2 else []
  let probes := hdr.length+tail.length
  unless probes ≤ 7 do throw <| IO.userError "visits"
  return (estimate,probes)

def small : IO Unit := do
  let mut trials := 0
  let mut hits := 0
  for (kind,four) in Cases.shapes do
    for n in [6,31,32] do
      for q in [0,1] do
        for shape in Cases.choices kind n q four true do
          for i in [:shape.size+1] do
            let b := Block.mk true 2 i (shape.payload.take i)
            for p in [Seq.Count.Rule.firstByte,.numeric] do
              let (save,_) ← probe p b
              if save == 0 then hits := hits+1
              trials := trials+1
  for x in [:256] do
    for y in [:256] do
      let bs := [UInt8.ofNat x,UInt8.ofNat y]
      let (save,_) ← probe .firstByte ⟨true,2,2,bs⟩
      if save == 0 then hits := hits+1
      trials := trials+1
  IO.println s!"{trials} probes, {hits} unchanged, {trials-hits} changed"

def one (dir : System.FilePath) (path mode : String) : IO Unit := do
  let key := (System.FilePath.mk path).fileName.getD "input"
  let wire := (← IO.FS.readBinFile (path++"."++mode++".zst")).toList
  let some frames := readSeries (wire.length/8) wire | throw <| IO.userError "framing"
  let mut total := 0
  let mut coded := 0
  let mut changes := 0
  let mut samples := 0
  let mut saved := 0
  for frame in frames do
    match frame with
    | .skip .. => continue
    | .standard _ blocks _ =>
      for b in blocks do
        let (diff,visits) ← probe .firstByte b
        saved := saved+diff
        total := total+1
        samples := samples+visits
        if b.kind == 2 then coded := coded+1
        if diff > 0 then changes := changes+1
  let some normalized := project .firstByte wire | throw <| IO.userError "projection"
  unless normalized.length+saved == wire.length && (saved == 0) == (wire == normalized) &&
      project .numeric normalized == some normalized do throw <| IO.userError "extent"
  IO.FS.writeBinFile (dir / s!"{key}.{mode}.zst") ⟨normalized.toArray⟩
  IO.println s!"{key},{mode},{wire.length},{total},{coded},{samples},{changes},{saved}"

end ZBypassStudy

def main (args : List String) : IO Unit := do
  let dir::inputs := args | return ← ZBypassStudy.small
  IO.FS.createDirAll dir
  IO.println "case,mode,source,blocks,compressed,samples,changes,saved"
  for path in inputs do
    for mode in ["1","3","9","19","group-priced-4096-16"] do ZBypassStudy.one dir path mode
