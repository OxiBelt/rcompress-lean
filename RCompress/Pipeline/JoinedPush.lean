import RCompress.Pipeline.WriterFold

namespace RCompress.Wire

theorem Reservoir.associative (a b c : Reservoir) :
    (a.join b).join c = a.join (b.join c) := by
  simp [join,Nat.mul_add,Nat.add_assoc,Nat.pow_add,Nat.mul_assoc]

namespace Writer

def before (capacity : Nat) (s : Writer) (a : Reservoir) :=
  if s.pending.size+a.size ≤ capacity then s else s.drain

def joined (capacity : Nat) (s : Writer) (a b : Reservoir) :=
  let base := before capacity s a
  if base.pending.size+a.size+b.size ≤ capacity then base.insert (a.join b)
  else (base.insert a).drain.insert b

theorem staged (w : Nat) (s : Writer) (a : Reservoir) :
    (before w s a).insert a = push w s a := by
  unfold before push;split <;> rfl

/-- Fuse only after resolving the first drain. This preserves the
    exact buffer and pending words chosen by the two scalar pushes. -/
theorem scalar (w : Nat) (s : Writer) (a b : Reservoir) :
    joined w s a b = push w (push w s a) b := by
  rw [← staged w s a,push]
  let start := before w s a
  by_cases fit : start.pending.size+a.size+b.size ≤ w
  · have room : (start.insert a).pending.size + b.size ≤ w := fit
    rw [ite_eq_left room,joined,ite_eq_left fit]
    simp only [insert,Reservoir.associative]
  · have no : ¬(start.insert a).pending.size + b.size ≤ w := fit
    rw [ite_eq_right no,joined,ite_eq_right fit]

theorem fits_pair {w : Nat} {s : Writer} {a b : Reservoir}
    (valid : s.Valid) (left : a.Valid) (right : b.Valid) (width : b.size+7 ≤ w) :
    Limited w (joined w s a b) ∧ (joined w s a b).bits = s.bits ++ (a.bits ++ b.bits) := by
  rw [scalar]
  obtain ⟨v,x⟩ := push_ok (w := w) valid left
  obtain ⟨u,y⟩ := push_ok (w := w) v right
  exact ⟨⟨u,push_size v width⟩,by rw [y,x,List.append_assoc]⟩

end Writer
end RCompress.Wire
