import RCompress.Formats.Container.Profiles.PossibleProfiles
import RCompress.Formats.Container.LayoutRefusal

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

def other : Profile := ⟨.ordering,true⟩

def blocked (m : Monitor) :=
  LayoutState.dead (m.read relaxed) && LayoutState.dead (m.read other)

variable {m : Monitor}

theorem stays (dead : blocked m) (a : Located) : blocked (m.update a) := by
  rw [blocked,Bool.and_eq_true,dispatch,dispatch]
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp dead
  exact ⟨LayoutState.irreversible _ _ _ l,LayoutState.irreversible _ _ _ r⟩

theorem permanent (dead : blocked m) (xs : List Located) :
    blocked (xs.foldl Monitor.update m) := by
  induction xs generalizing m with
  | nil => exact dead
  | cons a xs ih => exact ih (stays dead a)

theorem deadCode (q : Scores) (left : q.read relaxed = false) (right : q.read other = false) :
    verdict q = .neither := by
  rcases q with ⟨_|_,_,_,_⟩ <;>
    simp [Scores.read,relaxed,other,extended] at left right <;> simp [verdict,left,right]

theorem noLayout (dead : blocked m) (size : Nat) : verdict (tally size m) = .neither := by
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp dead
  apply deadCode
  · rw [answer,LayoutState.terminal _ _ l]
  · rw [answer,LayoutState.terminal _ _ r]

end RCompress.Container.Profiles
