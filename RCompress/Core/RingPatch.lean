import RCompress.Core.RingStrip

namespace RCompress.LZ.Rotate

/-- The two payloads are evaluated before both stores. The commit
    path has no dependency on an old copy of the mutable ring. -/
structure Patch where
  left : Array UInt8
  right : Array UInt8
  deriving BEq, Repr

def patch (p : Plan) (f : Nat → UInt8) : Patch :=
  ⟨Array.ofFn fun i : Fin p.low => f i.val,
   Array.ofFn fun i : Fin p.high => f (p.cursor+i.val)⟩

def write (p : Plan) (a : Patch) (s : Ring) : Ring :=
  let w := s.cells.size
  let f := fun i => a.left[i]?.getD 0
  let g := fun i => a.right[i-p.cursor]?.getD 0
  let intermediate := strip w s.cursor f s.cells 0 p.low
  let cells := strip w s.cursor g intermediate p.cursor p.high
  ⟨cells,physical w s.cursor p.cursor,w⟩

variable {p : Plan} {s : Ring} {w y : Nat}

theorem scratch (p : Plan) (f : Nat → UInt8) :
    (patch p f).left.size + (patch p f).right.size = p.writes := by
  simp [patch,Plan.writes]

theorem write_size (p : Plan) (a : Patch) (s : Ring) : (write p a s).cells.size = s.cells.size :=
  by simp [write,strip_size]

theorem changed (ok : p.Valid w) (cur : s.cursor < w) (capacity : s.cells.size = w)
    (room : y < w) (f : Nat → UInt8) :
    (write p (patch p f) s).cells[physical w s.cursor y]? =
      if p.active y then some (f y) else s.cells[physical w s.cursor y]? := by
  obtain ⟨a,b,c⟩ := ok
  simp only [write,capacity]
  rw [strip_byte cur (by rw [strip_size,capacity]) room _ _ _ c,
    strip_byte cur capacity room _ _ _ (by omega)]
  simp only [Plan.active,decide_eq_true_eq,Nat.zero_add,patch,Array.getElem?_ofFn]
  by_cases early : y < p.low
  · simp [early,show ¬p.cursor ≤ y by omega]
  · by_cases later : p.cursor ≤ y ∧ y < p.cursor+p.high
    · have place : y-p.cursor < p.high := by omega
      simp [early,later,place,Nat.add_sub_of_le later.1]
    · simp [early,later]

theorem read (ok : p.Valid w) (cur : s.cursor < w) (capacity : s.cells.size = w)
    (room : y < w) (f : Nat → UInt8) :
    let i := physical w p.cursor y
    (write p (patch p f) s).read (w-y) =
      if p.active i then f i else s.read (w-i) := by
  have before := (inverse ok.1 room).1
  simp only [Ring.read,write_size,capacity,loc _ room,loc _ before]
  rw [show (write p (patch p f) s).cursor = physical w s.cursor p.cursor by
    simp [write,capacity]]
  rw [composed cur ok.1 room,changed ok cur capacity before]
  split <;> rfl

end RCompress.LZ.Rotate
