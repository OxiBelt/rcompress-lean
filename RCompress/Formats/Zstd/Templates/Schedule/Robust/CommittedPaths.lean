import RCompress.Formats.Zstd.Templates.Schedule.Robust.RobustFrame
import RCompress.Formats.Zstd.Templates.Schedule.FrameCost

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- Physical commitments expose the exit table. Ignore the last
    flag here, allowing any assignment in the lower-bound class. -/
inductive Locked : State → List Bytes → List Block → State → Prop where
  | nil (s) : Locked s [] [] s
  | store {s x xs b bs t} : Plain b x → Locked s xs bs t →
      Locked s (x::xs) (b::bs) t
  | coded {s x xs bs t} (p : Plan) (last : Bool) :
      p.valid (tracks s).tree x → Locked (some p.origin) xs bs t →
      Locked s (x::xs) (p.block last x::bs) t

variable {s t : State} {ms : List Mark} {xs : List Bytes} {bs : List Block} {n : Nat}

theorem project (locked : Locked s xs bs t) :
    ∃ marks k, Route s (jobs xs) marks k ∧ exitState s marks = t ∧ k ≤ (Group.body bs).length := by
  induction locked with
  | nil => exact ⟨[],0,.nil _,rfl,Nat.le_refl 0⟩
  | @store s x xs b bs t plain _ ih =>
    obtain ⟨m,k,path,last,le⟩ := ih
    refine ⟨m,_,.keep path,last,?_⟩
    rw [Group.body,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (select_min plain false) le
  | @coded s x xs bs t p last good _ ih =>
    obtain ⟨m,k,path,eq,le⟩ := ih
    refine ⟨_,_,.use (a := p.origin) (inRange.mpr good.1) path,eq,?_⟩
    rw [Group.body,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (useBound good _) le

theorem segmentSpec (path : Route s (jobs xs) ms n) (last : Bool) :
    Locked s xs (segment last s ms xs.length xs) (exitState s ms) ∧
    (Group.body (segment last s ms xs.length xs)).length = n := by
  induction xs generalizing s ms n with
  | nil =>
    cases path
    exact ⟨.nil _,rfl⟩
  | cons x xs ih =>
    change Route s (job x :: jobs xs) ms n at path
    rw [List.length_cons,segment,Nat.add_sub_cancel]
    cases path with
    | keep tail =>
      rw [miss tail]
      obtain ⟨locked,total⟩ := ih tail
      refine ⟨.store (select_plain ..) locked,?_⟩
      rw [Group.body,List.flatMap_cons,List.length_append]
      exact congr (congrArg Nat.add (plainCost x (last && xs.isEmpty))) total
    | @use _ _ _ rest _ a hit tail =>
      rw [show (jobs xs).length = xs.length from List.length_map _,pull,ite_eq_left rfl]
      obtain ⟨locked,total⟩ := ih tail
      refine ⟨.coded (plan s a) _ (permitted hit s) locked,?_⟩
      rw [Group.body,List.flatMap_cons,List.length_append]
      exact congr (congrArg Nat.add (codedCost s a x (last && xs.isEmpty))) total

end Robust

end RCompress.Zstd.Templates.Schedule
