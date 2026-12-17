import RCompress.Formats.Brotli.Segmentation.StoredMasks

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

structure Cached where
  source : Bytes
  bits : UInt64

def build (m : Layout) (xs : Bytes) : Cached :=
  ⟨xs,if xs.length ≤ 32 then snapshot m xs else 0⟩

def Cached.apply (w : Cached) (op : Rewrite) (every : Bool) :=
  if !every then leading op w.source
  else if w.source.length ≤ 32 then
    execute op true w.source (readMask w.bits w.source.length op)
  else Lane.vector op true w.source

def Cached.action (w : Cached) (a : Action) : Bytes :=
  match a with
  | .all op => w.apply op true
  | .first op => w.apply op false
  | other => other.run w.source

def Cached.result (w : Cached) (t : Transform) :=
  t.lead ++ w.action t.op ++ t.trail

def many (m : Layout) (xs : Bytes) (ts : Array Transform) :=
  let q := build m xs
  ts.map q.result

theorem cachedEq (m : Layout) (xs : Bytes) (op : Rewrite) (every : Bool) :
    (build m xs).apply op every = applyUnits op every xs := by
  cases every with
  | false => exact leadingEq op xs
  | true =>
    simp only [Cached.apply,build,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split
    next short => rw [readBack short m op,sameEngine]
    next => exact Lane.exact ..

theorem effectEq (m : Layout) (xs : Bytes) (a : Action) :
    (build m xs).action a = a.run xs := by
  cases a with
  | first op => exact cachedEq m xs op false
  | all op => exact cachedEq m xs op true
  | _ => rfl

theorem wordEq (m : Layout) (xs : Bytes) (t : Transform) :
    (build m xs).result t = t.run xs := by
  rw [Cached.result,effectEq,Transform.run]

theorem allResults (m : Layout) (xs : Bytes) (ts : Array Transform) :
    many m xs ts = ts.map (fun t => t.run xs) := by
  have eq : (build m xs).result = fun t => t.run xs := funext (wordEq m xs)
  simp only [many,eq]

theorem item (m : Layout) (xs : Bytes) (ts : Array Transform) (i : Nat) :
    (many m xs ts)[i]? = ts[i]?.map (fun t => t.run xs) := by
  rw [allResults,Array.getElem?_map]

end Tile

end RCompress.Brotli.Segment
