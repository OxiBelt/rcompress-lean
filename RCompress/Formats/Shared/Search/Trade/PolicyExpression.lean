import RCompress.Formats.Shared.Search.Trade.ChoiceCover

namespace RCompress.Shared.Search.Trade
open Brotli Share

/-- A finite space. A series node combines independent charges.
    A shared setup must be factored outside that node. -/
inductive Space where
  | leaf (p : Point)
  | either (x y : Space)
  | series (x y : Space)

namespace Space

def Has : Space → Point → Prop
  | .leaf p => fun q => q = p
  | .either x y => fun q => x.Has q ∨ y.Has q
  | .series x y => Together x.Has y.Has

def expand : Space → List Point
  | .leaf p => [p]
  | .either x y => x.expand ++ y.expand
  | .series x y => cross x.expand y.expand

def solve : Space → List Point
  | .leaf p => [p]
  | .either x y => thin (x.solve ++ y.solve)
  | .series x y => thin (cross x.solve y.solve)

theorem expanded (s : Space) (p : Point) : p ∈ s.expand ↔ s.Has p := by
  induction s generalizing p with
  | leaf a => simp [expand,Has]
  | either x y a b => simp only [expand,Has,List.mem_append,a,b]
  | series x y a b =>
    rw [Has,expand,cross,List.mem_flatMap]
    constructor
    · rintro ⟨i,h,m⟩
      obtain ⟨j,hit,rfl⟩ := List.mem_map.mp m
      exact ⟨i,j,(a _).mp h,(b _).mp hit,rfl⟩
    · rintro ⟨i,j,h,k,rfl⟩
      exact ⟨i,(a _).mpr h,List.mem_map.mpr ⟨j,(b _).mpr k,rfl⟩⟩

theorem represents (s : Space) : Summary s.solve s.Has := by
  induction s with
  | leaf p =>
    rw [solve,Has]
    exact ⟨fun _ h => List.mem_singleton.mp h,
      fun q eq => ⟨q,List.mem_singleton.mpr eq,Bill.Fits.refl _⟩⟩
  | either x y a b => exact (a.either b).filter
  | series x y a b => exact (a.paired b).filter

theorem unique (s : Space) : Clean s.solve := by
  cases s with
  | leaf => simp [solve,Clean]
  | either | series => exact clean _

def Reach (s : Space) (b : Bill) := ∃ p, s.Has p ∧ p.bill = b

theorem efficient (s : Space) (b : Bill) :
    (∃ p ∈ s.solve, p.bill = b) ↔ Bill.Efficient s.Reach b := by
  constructor
  · rintro ⟨p,mem,rfl⟩
    refine ⟨⟨p,s.represents.valid _ mem,rfl⟩,?_⟩
    rintro _ ⟨q,h,rfl⟩ le
    obtain ⟨z,k,less⟩ := s.represents.complete q h
    have eq := separated s.unique k mem (less.trans le)
    subst z
    exact less.antisymm le
  · rintro ⟨⟨p,yes,rfl⟩,best⟩
    obtain ⟨q,mem,le⟩ := s.represents.complete p yes
    exact ⟨q,mem,(best _ ⟨q,s.represents.valid _ mem,rfl⟩ le).symm⟩

end Space

end RCompress.Shared.Search.Trade
