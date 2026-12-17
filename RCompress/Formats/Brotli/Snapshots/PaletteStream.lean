import RCompress.Formats.Brotli.Snapshots.WordResolution
import RCompress.Formats.Brotli.Segmentation.PreparedStream
import RCompress.Formats.Brotli.Reference.ContextEnvelope

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

def reader (ps : List Source) (contexts : Option (Array Nat)) : Tile.Resolver :=
  fun ctx n id => do
    match contexts with
    | none => search n ps id
    | some choices =>
      let i ← choices[ctx]?
      let p ← ps[i]?
      search n (p::ps.eraseIdx i) id

theorem faithful {ps : List Source} {d : Sources} (aligned : ps.map Source.dict = d.staticLists)
    (valid : ∀ p ∈ ps, Good p) : Tile.Faithful d (reader ps d.contexts) := by
  intro ctx n id
  simp only [reader,Sources.order,←aligned]
  cases d.contexts with
  | none => exact searchEq valid n id
  | some choices =>
    dsimp only
    cases choices[ctx]? with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some,List.getElem?_map]
      cases h : ps[i]? with
      | none => rfl
      | some p =>
        obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
        have members : ∀ x ∈ ps[i]::ps.eraseIdx i, Good x := fun x mem =>
          valid x ((Shared.remove_front ps i lt).mem_iff.mp mem)
        simp [searchEq members,Brotli.Singleton.Boundary.Context.erase_map]

def attach (d : Sources) (ps : List Source) : Tile.Installed :=
  ⟨d,reader ps d.contexts⟩

@[noinline] def install (f : Builder) (cap : Nat) (d : Sources) :=
  let pages := d.staticLists.map (make f cap)
  attach d pages

theorem agreement {f : Builder} (ok : Verified f) (cap : Nat) (d : Sources)
    (ctx : ContextTables) (ext : Bool) :
    (install f cap d).inflate ctx ext = Brotli.decode ctx d ext := by
  let ps := d.staticLists.map (make f cap)
  have aligned : ps.map Source.dict = d.staticLists := by
    simp [ps,make,List.map_map,Function.comp_def]
  have good (p) (h : p ∈ ps) : Good p := by
    obtain ⟨dict,_,rfl⟩ := List.mem_map.mp h
    exact prepared ok _ _
  exact Tile.Installed.lawful (attach d ps) (faithful aligned good) _ _

def shared (f : Builder) (cap : Nat) (s : Standard) (large : Bool)
    (raw : Bytes) (k : Nat) (xs : Bytes) := do
  let file ← Shared.File.read large raw
  (install f cap (file.compile s)).inflate s.context true k xs

theorem sharedEq {f : Builder} (ok : Verified f) (cap : Nat) :
    shared f cap = Shared.decompress := by
  funext s large raw k xs
  simp only [shared,agreement ok,Shared.decompress,Shared.inflate]

theorem ordinaryEq {f : Builder} (ok : Verified f) (cap : Nat) (s : Standard) :
    (install f cap (ordinary s)).inflate s.context false = Brotli.decompress s :=
  agreement ok cap (ordinary s) s.context false

end Palette

end RCompress.Brotli.Snapshots
