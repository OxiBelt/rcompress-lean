import RCompress.Formats.Brotli.Snapshots.PooledSources
import RCompress.Formats.Brotli.Snapshots.PaletteStream
import RCompress.Formats.Shared.Masks.FrameDecoder

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

namespace Pool
open Shared Shared.Masks

@[noinline] def provision (f : Builder) (plan : Shared.Masks.Plan)
    (s : Standard) (file : Shared.File) : Tile.Installed :=
  let l := library s file.tables
  let b := file.tables.map.pairs
  let ps := Pool.install f l (plan l b) b
  let d : Sources := ⟨file.lz.toArray,ps.map Source.dict,
    file.tables.map.contexts.map (fun xs => (xs.map UInt8.toNat).toArray)⟩
  Palette.attach d ps

def readFile (f : Builder) (plan : Shared.Masks.Plan) (s : Standard)
    (big : Bool) (raw : Bytes) :=
  (Shared.File.read big raw).map (provision f plan s)

def decode (f : Builder) (plan : Shared.Masks.Plan) (s : Standard)
    (big : Bool) (raw : Bytes) (k : Nat) (wire : Bytes) := do
  let p ← readFile f plan s big raw
  p.inflate s.context true k wire

theorem refinement {f : Builder} (ok : Verified f) (plan : Shared.Masks.Plan)
    (s : Standard) (file : Shared.File) :
    (provision f plan s file).inflate s.context true = Shared.inflate s file := by
  let l := library s file.tables
  let bs := file.tables.map.pairs
  let ps := Pool.install f l (plan l bs) bs
  have h : ps.map Source.dict = (file.compile s).staticLists := aligned f s _ _
  have assignment : provision f plan s file = Palette.attach (file.compile s) ps := by
    simp only [provision,aligned,Shared.File.compile,ps,l,bs]
  rw [assignment]
  exact Tile.Installed.lawful _ (Palette.faithful h (prepared ok l _ _)) _ _

theorem exact {f : Builder} (ok : Verified f) (plan : Shared.Masks.Plan) :
    Pool.decode f plan = Shared.decompress := by
  funext s big raw k wire
  simp only [Pool.decode,readFile,Shared.decompress]
  cases Shared.File.read big raw <;> simp [refinement ok]

theorem stream {f : Builder} (ok : Verified f) (plan : Shared.Masks.Plan)
    {s : Standard} {large : Bool} {raw xs out : Bytes} {k : Nat} :
    Pool.decode f plan s large raw k xs = some out ↔
       out.length ≤ k ∧ Shared.Represents s large raw xs out := by
  rw [exact ok,Shared.decompress_iff]

end Pool

end Palette

end RCompress.Brotli.Snapshots
