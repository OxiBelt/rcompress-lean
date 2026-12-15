import RCompress.Algorithms.Waves.IssueFold
import RCompress.Algorithms.Waves.HistorySpace

namespace RCompress.LZ.Wave.Rebase.Buffer

def waiting : List Task → Nat → Nat
  | [], _ => 0
  | t::ts, i => if i < t.lanes then i else waiting ts (i-t.lanes)

theorem pending (ts : List Task) (i : Nat) : waiting ts i ≤ i := by
  induction ts generalizing i with
  | nil => exact Nat.zero_le _
  | cons t ts ih => rw [waiting];split <;> first | exact Nat.le_refl _ | exact Nat.le_trans (ih _) (Nat.sub_le ..)

variable {α : Type} (emit : α → UInt8 → α) {menu : List Mode} {cap i : Nat}
    {h out : Bytes} {tasks : List Task} {t : Task} {xs : List Op}

def held (cap : Nat) (h : Bytes) (tasks : List Task) (s : α) (ops : List Op) : State α :=
  ⟨retain cap h,tasks,ops.length,ops.reverse,s⟩

theorem incomplete (before : List Op) (s : α)
    (yes : t.mode ∈ menu) (room : t.lanes ≤ t.mode.width)
    (short : before.length+xs.length < t.lanes) :
    xs.foldl (push emit menu cap) (some (held cap h (t::tasks) s before)) =
      some (held cap h (t::tasks) s (before++xs)) := by
  induction xs generalizing before with
  | nil => rw [List.foldl_nil,List.append_nil]
  | cons x xs ih =>
    rw [List.length_cons] at short
    rw [List.foldl_cons,push,Option.bind_some,held,advance]
    simp only
    have good : (before.length ≠ 0 ∨ t.mode ∈ menu) ∧ t.lanes ≤ t.mode.width ∧
        before.length < t.lanes := ⟨Or.inr yes,room,by omega⟩
    simp only [ite_eq_left good,ite_eq_left (show before.length+1 < t.lanes by omega)]
    have next := ih (before++[x]) (by rw [List.length_append,List.length_singleton];omega)
    rw [List.append_assoc,List.singleton_append,held,List.length_append,List.length_singleton,
      List.reverse_append,List.reverse_singleton,List.singleton_append] at next
    exact next

end RCompress.LZ.Wave.Rebase.Buffer

namespace RCompress.LZ.Wave.Rebase.Buffer

variable {α : Type} (emit : α → UInt8 → α) {menu : List Mode} {cap i : Nat}
    {h out : Bytes} {tasks : List Task} {xs : List Op}

theorem prefixState (s : α) (valid : Schedule menu xs tasks) (room : demand xs ≤ cap)
    (run : execute h xs = some out) (le : i ≤ xs.length) :
    let visible := out.take (i - waiting tasks i)
    ∃ z, (xs.take i).foldl (push emit menu cap) (some (start cap h tasks s)) = some z ∧
      z.count = waiting tasks i ∧ z.history = retain cap (h++visible) ∧
      z.sink = visible.foldl emit s := by
  induction valid generalizing i s h out with
  | nil =>
    cases run
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨_,rfl,rfl,by simp [start],rfl⟩
  | @issue a b m tail yes legal _ ih =>
    obtain ⟨u,v,first,more,rfl⟩ := Wave.split run
    obtain ⟨left,right⟩ := space room
    have len := Wave.size first
    rw [List.length_append] at le
    dsimp only
    by_cases short : i < a.length
    · have fit : ([] : List Op).length + (a.take i).length < (Task.mk m a.length).lanes := by
        rw [List.length_nil,List.length_take];exact Nat.lt_of_le_of_lt
          (by rw [Nat.zero_add];exact Nat.min_le_left ..) short
      have state := incomplete (tasks := tail) (cap := cap) (h := h) emit [] s yes legal.2.1 fit
      rw [List.nil_append] at state
      rw [waiting,ite_eq_left short,Nat.sub_self,List.take_zero,List.append_nil,
        List.take_append_of_le_length (Nat.le_of_lt short)]
      exact ⟨_,state,by rw [held];dsimp only;rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt short)],
        rfl,rfl⟩
    · have done := Nat.le_of_not_gt short
      have bound := pending tail (i-a.length)
      have visible : i-waiting tail (i-a.length) =
          u.length + (i-a.length-waiting tail (i-a.length)) := by omega
      obtain ⟨z,eq,count,hist,sink⟩ := ih (h := h++u) (i := i-a.length)
        (u.foldl emit s) right more (by omega)
      have piece (j : Nat) : (u++v).take (u.length+j) = u++v.take j := by
        rw [List.take_append,List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rw [waiting,ite_eq_right short,visible,piece]
      rw [List.take_append,List.take_of_length_le done,List.foldl_append,issue emit _ yes legal left first]
      rw [List.append_assoc] at hist
      exact ⟨z,eq,count,hist,by rw [List.foldl_append];exact sink⟩

end RCompress.LZ.Wave.Rebase.Buffer
