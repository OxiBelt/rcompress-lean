import RCompress.Formats.Deflate.Learned.SkylineFrontier
import RCompress.Formats.Deflate.Learned.LearnedEnvelope

namespace RCompress.Deflate.Learned.Skyline.Network
open RCompress.Deflate.Dynamic

structure Node where
  limits : Skyline.Limits
  emit : Nat → Nat → List Nat

def join (x y : Node) : Node :=
  ⟨combine x.limits y.limits,fun lo hi =>
    x.emit lo (min y.limits.cost hi) ++ y.emit (max lo x.limits.lane) hi⟩

def leaf (b : Books) (w : Nat) : Option Nat → Node
  | none => ⟨neutral,fun _ _ => []⟩
  | some d =>
    let v := cell b w d
    ⟨combine v neutral,fun lo hi => if lo < v.lane ∧ v.cost < hi then [d] else []⟩

def Models (b : Books) (w : Nat) (ds : List (Option Nat)) (u : Node) :=
  u.limits = summary b w (ds.filterMap id) ∧
    ∀ lo hi, hi ≤ 29 → u.emit lo hi = scan b w (ds.filterMap id) lo hi

variable {b : Books} {w : Nat} {xs ys : List (Option Nat)} {u v : Node}

theorem atom (b : Books) (w : Nat) (d : Option Nat) : Models b w [d] (leaf b w d) := by
  cases d with
  | none => exact ⟨rfl,fun _ _ _ => rfl⟩
  | some d =>
    refine ⟨rfl,?_⟩
    intro lo hi _
    rfl

theorem empty (b : Books) (w : Nat) : Models b w [] (leaf b w none) :=
  ⟨rfl,fun _ _ _ => rfl⟩

theorem parallel (one : Models b w xs u) (two : Models b w ys v) :
    Models b w (xs++ys) (join u v) := by
  refine ⟨?_,?_⟩
  · simp only [join,List.filterMap_append,one.1,two.1,joined]
  intro lo hi small
  simp only [join,one.1,two.1,List.filterMap_append,split_at b w _ _ _ small]
  rw [one.2 _ _ (Nat.le_trans (Nat.min_le_right ..) small),two.2 _ _ small]

end RCompress.Deflate.Learned.Skyline.Network
