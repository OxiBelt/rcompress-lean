import RCompress.Formats.Brotli.Segmentation.ReadbackArrays
import RCompress.Formats.Brotli.Reference.ContextEnvelope

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Shelf

def select (ps : List Page) (contexts : Option (Array Nat)) (ctx : Nat) :
    Option (List Page) := do
  match contexts with
  | none => some ps
  | some choices =>
    let i ← choices[ctx]?
    let p ← ps[i]?
    return p :: ps.eraseIdx i

def seek (m : Layout) (n : Nat) : List Page → Nat → Option Bytes
  | [], _ => none
  | p :: ps, id =>
    let cap := p.dict.capacity n
    if id < cap then Page.get m p n id else seek m n ps (id-cap)

def prepare (m : Layout) (limit : Nat) (s : Sources) :=
  s.staticLists.map (Page.make m limit)

def read (m : Layout) (ps : List Page) (contexts : Option (Array Nat))
    (ctx n id : Nat) := do
  let pages ← select ps contexts ctx
  seek m n pages id

theorem selectEq (m : Layout) (limit : Nat) (s : Sources) (ctx : Nat) :
    select (prepare m limit s) s.contexts ctx =
      (s.order ctx).map (List.map (Page.make m limit)) := by
  simp only [select,prepare,Sources.order]
  cases s.contexts with
  | none => rfl
  | some choices =>
    dsimp only
    cases choices[ctx]? with
    | none => rfl
    | some i =>
      simp only [Option.bind_eq_bind,Option.bind_some,List.getElem?_map]
      cases s.staticLists[i]? <;> simp [Singleton.Boundary.Context.erase_map]

theorem seekEq (m : Layout) (limit n : Nat) (ds : List Dictionary) (id : Nat) :
    seek m n (ds.map (Page.make m limit)) id = lookup n ds id := by
  induction ds generalizing id with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,seek,lookup]
    simp only [Page.getEq,ih]
    rfl

theorem readEq (m : Layout) (limit : Nat) (s : Sources) (ctx n id : Nat) :
    read m (prepare m limit s) s.contexts ctx n id =
      (s.order ctx).bind (fun ds => lookup n ds id) := by
  rw [read,selectEq]
  cases s.order ctx with
  | none => rfl
  | some ds => exact seekEq m limit n ds id

theorem accepts (m : Layout) (limit : Nat) (s : Sources) (ctx n id : Nat) (out : Bytes) :
    read m (prepare m limit s) s.contexts ctx n id = some out ↔
      ∃ ds, s.order ctx = some ds ∧ Static n ds id out := by
  simp only [readEq,Option.bind_eq_some_iff,lookup_iff]

end Shelf

end Tile

end RCompress.Brotli.Segment
