import RCompress.Formats.Brotli.Segmentation.PerWordFlags

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Cached

/-- A bank stores at most the first limit masks. A miss keeps the
    scalar semantics and never substitutes a zero mask. -/
def seed (m : Layout) (limit : Nat) (w : WordList) (n : Nat) :=
  ((List.range (min limit (population w.depths n))).map fun i =>
    (build m (w.fetch n i)).bits).toArray

def read (m : Layout) (w : WordList) (n : Nat) (words : Array UInt64) (i : Nat) :=
  let xs := w.fetch n i
  match words[i]? with
  | none => build m xs
  | some v => Cached.mk xs v

theorem length (m : Layout) (limit : Nat) (w : WordList) (n : Nat) :
    (seed m limit w n).size = min limit (population w.depths n) := by simp [seed]

theorem load (m : Layout) (limit : Nat) (w : WordList) (n i : Nat) :
    read m w n (seed m limit w n) i = build m (w.fetch n i) := by
  rw [read]
  by_cases h : i < min limit (population w.depths n)
  · simp only [seed,List.getElem?_toArray,List.getElem?_map,List.getElem?_range h,Option.map_some]
    rfl
  · rw [Array.getElem?_eq_none (by rw [length];omega)]

def run (m : Layout) (w : WordList) (n : Nat) (words : Array UInt64)
    (i : Nat) (t : Transform) : Bytes :=
  match t.op with
  | .all _ => (read m w n words i).result t
  | _ => Lane.word (hybrid m) t (w.fetch n i)

theorem exact (m : Layout) (limit : Nat) (w : WordList) (n i : Nat) (t : Transform) :
    run m w n (seed m limit w n) i t = t.run (w.fetch n i) := by
  unfold run
  split
  · rw [load,Tile.wordEq]
  · exact Lane.wordEq (bypass m) _ _

def get (m : Layout) (d : Dictionary) (n : Nat) (masks : Array UInt64)
    (id : Nat) : Option Bytes := do
  let count := population d.words.depths n
  if count = 0 then none else
    let t ← d.transforms[id/count]?
    return run m d.words n masks (id%count) t

theorem lookup (m : Layout) (limit : Nat) (d : Dictionary) (n i : Nat) :
    get m d n (seed m limit d.words n) i = d.get n i := by
  simp only [get,Dictionary.get,exact]
end Cached

end Tile

end RCompress.Brotli.Segment
