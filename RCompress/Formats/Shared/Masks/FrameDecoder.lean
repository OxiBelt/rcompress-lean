import RCompress.Formats.Shared.Masks.StagedBindings
import RCompress.Formats.Shared.Masks.ResolverOrder

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

abbrev Plan := Library → List Binding → List Need

def cover (policy : Policy) : Plan := fun l => requests l policy

@[noinline] def install (m : Tile.Layout) (plan : Plan) (s : Standard) (f : File) : Installed :=
  let l := library s f.tables
  let bs := f.tables.map.pairs
  let ps := pages m l (plan l bs) bs
  let src : Sources := ⟨f.lz.toArray,ps.map Page.dict,
    f.tables.map.contexts.map (fun xs => (xs.map UInt8.toNat).toArray)⟩
  attach m src ps

def loadFile (m : Tile.Layout) (plan : Plan) (s : Standard) (large : Bool) (raw : Bytes) :=
  (File.read large raw).map (install m plan s)

def decompress (m : Tile.Layout) (plan : Plan) (s : Standard) (large : Bool)
    (raw : Bytes) (k : Nat) (wire : Bytes) := do
  let installed ← loadFile m plan s large raw
  installed.inflate s.context true k wire

theorem built (m : Tile.Layout) (plan : Plan) (s : Standard) (f : File) :
    install m plan s f = attach m (f.compile s)
      (pages m (library s f.tables)
        (plan (library s f.tables) f.tables.map.pairs) f.tables.map.pairs) := by
  simp only [install,projection,Library.entry,File.compile]

theorem full (m : Tile.Layout) (plan : Plan) (s : Standard) (f : File) :
    (install m plan s f).inflate s.context true = Shared.inflate s f := by
  rw [built]
  exact preserves (s := f.compile s) (aligned m s f.tables _) _ _

theorem decoder (m : Tile.Layout) (plan : Plan) : decompress m plan = Shared.decompress := by
  funext s large raw k wire
  simp only [decompress,loadFile,Shared.decompress]
  cases File.read large raw <;> simp [full]

theorem represents (m : Tile.Layout) (plan : Plan) {s : Standard} {large : Bool}
    {raw wire out : Bytes} {k : Nat} :
    decompress m plan s large raw k wire = some out ↔
      out.length ≤ k ∧ Shared.Represents s large raw wire out := by
  rw [decoder,Shared.decompress_iff]

end RCompress.Shared.Masks
