import RCompress.Formats.Brotli.Segmentation.MixedRadixStep

namespace RCompress.Brotli.Segment

namespace Joint

def Grid (s d : Nat) : Nat → Prop
  | 0 => True
  | k+1 => Aligned s d ∧ Grid (s*d) d k

theorem grids : Grid 1 3 3 ∧ Grid 27 4 4 :=
  ⟨⟨aligned.1,aligned.2.1,aligned.2.2.1,trivial⟩,⟨aligned.2.2.2.1,aligned.2.2.2.2.1,
    aligned.2.2.2.2.2.1,aligned.2.2.2.2.2.2,trivial⟩⟩

def whole (s d x m : Nat) : Nat → Nat
  | 0 => m
  | k+1 => whole (s*d) d x (moveBit s d x m) k

variable {s d x m k : Nat}

theorem inside (grid : Grid s d k) (lo : x < d) (h : Within m) :
    Within (whole s d x m k) := by
  induction k generalizing s m with
  | zero => exact h
  | succ k ih =>
    rw [Grid] at grid
    exact ih grid.2 (fits grid.1 lo h)

theorem exact (grid : Grid s d k) (lo : x < d) (h : Within m) (i : Nat) :
    (whole s d x m k).testBit i ↔ ∃ c, m.testBit c ∧ block s d x c k = i := by
  induction k generalizing s m with
  | zero => simp [whole,block]
  | succ k ih =>
    rw [Grid] at grid
    rw [whole,ih grid.2 (fits grid.1 lo h)]
    constructor
    · rintro ⟨b,inList,eq⟩
      obtain ⟨a,live,rfl⟩ := (moved grid.1 h x b).mp inList
      exact ⟨a,live,eq⟩
    · rintro ⟨a,live,eq⟩
      exact ⟨_,(moved grid.1 h x _).mpr ⟨a,live,rfl⟩,eq⟩

def transform (a : Tag) (i : Nat) := block 27 4 a.1 (block 1 3 a.2 i 3) 4

def move (a : Tag) (m : Nat) := whole 27 4 a.1 (whole 1 3 a.2 m 3) 4

theorem together {a : Tag} (good : a ∈ alphabet) (h : Within m) (i : Nat) :
    (move a m).testBit i ↔ ∃ c, m.testBit c ∧ transform a c = i := by
  obtain ⟨hs,hf⟩ := widths good
  rw [move,exact grids.2 hs (inside grids.1 hf h)]
  constructor
  · rintro ⟨b,member,eq⟩
    obtain ⟨c,hit,rfl⟩ := (exact grids.1 hf h b).mp member
    exact ⟨_,hit,eq⟩
  · rintro ⟨c,hit,eq⟩
    exact ⟨_,(exact grids.1 hf h _).mpr ⟨_,hit,rfl⟩,eq⟩

end Joint

end RCompress.Brotli.Segment
