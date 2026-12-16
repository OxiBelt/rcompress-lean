import RCompress.Algorithms.RepeatSpace
import RCompress.Algorithms.OffsetPrice

namespace RCompress.Zstd.Backward.Anchor
open RCompress.Zstd.Seq

/-- Least offset value if any member of the five-entry history envelope
    may be chosen afresh at this request. -/
def least (b : Repeats) (q : Request) : Nat :=
  let d := q.distance
  if d = b.first then 1
  else if q.literals = 0 then
    if d = b.second then 1 else if d = b.third then 2 else if d+1 = b.first then 3 else d+3
  else
    if d = b.second then 2 else if d = b.third then 3 else d+3

def Possible (b : Repeats) (q : Request) (v : Nat) :=
  ∃ r ∈ envelope b, ∃ t, Transition r q.literals v t ∧ t.first = q.distance

variable {b r t : Repeats} {q : Request} {v : Nat}

theorem positive (b : Repeats) (q : Request) : 0 < least b q := by
  unfold least
  dsimp only
  repeat' first | omega | split

theorem minimum (live : r ∈ envelope b) (step : Transition r q.literals v t)
    (dist : t.first = q.distance) : least b q ≤ v := by
  simp only [envelope,List.mem_cons,List.not_mem_nil,or_false] at live
  unfold Transition at step
  unfold least
  rcases live with rfl|rfl|rfl|rfl|rfl <;>
    rcases step with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;>
      simp only at * <;> grind

theorem attained (b : Repeats) (pos : 0 < q.distance) : Possible b q (least b q) := by
  have self := envelope_self b
  have raw : Possible b q (q.distance+3) :=
    ⟨b,self,_,alias_iff.mp (raw_alias b q.literals pos)⟩
  by_cases first : q.distance = b.first
  · rw [least];simp only [first,ite_true]
    by_cases zero : q.literals = 0
    · exact ⟨⟨b.first,b.first,b.first⟩,List.mem_cons_self,⟨b.first,b.first,b.first⟩,
        .inr (.inr (.inl ⟨.inr ⟨zero,rfl⟩,rfl⟩)),first.symm⟩
    · exact ⟨b,self,b,.inr (.inl ⟨Nat.pos_of_ne_zero zero,rfl,rfl⟩),first.symm⟩
  rw [least]
  simp only [first,ite_false]
  split
  next zero =>
    split
    next second =>
      exact ⟨b,self,_,.inr (.inr (.inl ⟨.inr ⟨zero,rfl⟩,rfl⟩)),second.symm⟩
    next =>
      split
      next third =>
        exact ⟨b,self,_,.inr (.inr (.inr (.inl ⟨.inr ⟨zero,rfl⟩,rfl⟩))),third.symm⟩
      next =>
        split
        next pred =>
          exact ⟨b,self,⟨b.first-1,b.first,b.second⟩,
            .inr (.inr (.inr (.inr ⟨zero,rfl,by omega,rfl⟩))),by dsimp;omega⟩
        next => exact raw
  next nonzero =>
    split
    next second =>
      exact ⟨b,self,_,.inr (.inr (.inl ⟨.inl ⟨Nat.pos_of_ne_zero nonzero,rfl⟩,rfl⟩)),second.symm⟩
    next =>
      split
      next third =>
        exact ⟨b,self,_,.inr (.inr (.inr (.inl ⟨.inl ⟨Nat.pos_of_ne_zero nonzero,rfl⟩,rfl⟩))),third.symm⟩
      next => exact raw

end RCompress.Zstd.Backward.Anchor
