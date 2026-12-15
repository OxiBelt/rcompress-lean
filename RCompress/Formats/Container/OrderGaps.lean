import RCompress.Formats.Container.PlacementTrade

namespace RCompress.Container.Placement.Trade

def prev : Event → List Event → Event
  | p, [] => p
  | _, e::es => prev e es

def Gap (left right : List Event) :=
  prev .other left ≠ .before ∧ right.headD .other ≠ .after

instance (left right : List Event) : Decidable (Gap left right) := by
  unfold Gap;infer_instance

theorem end_ignored (p : Event) (xs : List Event) :
    Borders p (xs++[Event.other]) ↔ Borders p xs := by
  induction xs generalizing p with
  | nil =>
    change Adjacent p .other ∧ Adjacent .other .other ↔ _
    exact and_iff_left (by decide)
  | cons e xs ih => rw [List.cons_append,Borders,Borders,ih]

theorem bridge (p : Event) (xs ys : List Event) :
    Borders p (xs++(.other::ys)) ↔
      Borders p (xs++ys) ∧ prev p xs ≠ .before ∧ ys.headD .other ≠ .after := by
  induction xs generalizing p with
  | nil =>
    cases ys with
    | nil => simp [Borders,Adjacent,prev,Event.starts]
    | cons e es =>
      simp only [List.nil_append,Borders,prev,List.headD_cons,Adjacent,Event.starts,Event.ends]
      grind
  | cons e xs ih =>
    rw [List.cons_append,List.cons_append,Borders,Borders,prev,ih]
    simp only [and_assoc]

theorem order_gap (xs ys : List Event) :
    ValidOrder (xs++[Event.other]++ys++[Event.other]) ↔
      ValidOrder (xs++ys) ∧ Gap xs ys := by
  unfold ValidOrder Gap
  rw [end_ignored,List.append_assoc xs [Event.other] ys,List.singleton_append,bridge]
  simp only [List.filterMap_append,List.filterMap_cons,Event.data,List.filterMap_nil,
    List.append_nil,and_assoc]

theorem count_gap (xs ys : List Event) :
    (xs++[Event.other]++ys++[Event.other]).countP Event.starts = (xs++ys).countP Event.starts := by
  simp only [List.countP_append,List.countP_cons,Event.starts,List.countP_nil]
  simp

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder

def requires (xs : List Event) := (scan false .other 0 xs).any (0 < ·)

theorem required (xs : List Event) : requires xs ↔ ValidOrder xs ∧ 0 < xs.countP Event.starts := by
  simp only [requires,Option.any_eq_true,scan_iff,ValidOrder,decide_eq_true_eq,Nat.zero_add]
  grind

def foundation (ps : List Piece) := requires ((rows ps).filterMap event)

def localGap (p r : Event) := decide (p ≠ .before ∧ r ≠ .after)

theorem valid (s : Split) : s.allowed ↔
    foundation (s.front++s.back) ∧ s.pos < 2^63 ∧
      Gap (s.left.filterMap event) (s.right.filterMap event) := by
  rw [Split.allowed_iff,foundation,required,Batch.divide,List.filterMap_append,
    Split.orderEvents,order_gap,count_gap]
  exact ⟨fun ⟨pos,⟨order,good⟩,any⟩ => ⟨⟨order,any⟩,pos,good⟩,
    fun ⟨⟨order,any⟩,pos,good⟩ => ⟨pos,⟨order,good⟩,any⟩⟩

theorem no_salvage (s : Split) (bad : foundation (s.front++s.back) = false)
    (p : Profile) : s.emit p = none := by
  rw [Split.emit,ite_eq_right fun h => Bool.false_ne_true (bad.symm.trans ((valid s).mp h).1)]

theorem previous_event (p : Event) (xs : List Event) :
    prev p xs = xs.getLast?.getD p := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    rw [prev,ih]
    cases xs with
    | nil => rfl
    | cons a as => rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (by simp)];rfl

end RCompress.Container.Placement.Trade
