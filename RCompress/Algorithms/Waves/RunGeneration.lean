import RCompress.Algorithms.Waves.ShortcutBands

namespace RCompress.LZ.Wave.Shortcut.Bands

variable {α : Type} (push : α → Run → α)

/-- A division-free loop. Increase the distance only after comparing
    the increment with the free history, so the sum stays in range. -/
def loop (cap d dist left : Nat) (s : α) : α :=
  if left = 0 then s
  else if 0 < d ∧ d < left ∧ d ≤ cap-dist then
    loop cap d (dist+d) (left-d) (push s ⟨dist,d⟩)
  else push s ⟨dist,left⟩
termination_by left
decreasing_by omega

def generate (cap d n : Nat) (s : α) := loop push cap d d n s

variable {q cap d n : Nat}

theorem continue_iff (pos : 0 < d) :
    (d < n-q*d ∧ d ≤ cap-(q+1)*d) ↔ q < periods cap d (n-1) := by
  rw [periods,Nat.lt_min]
  have first : q < cap/d-1 ↔ (q+2)*d ≤ cap := by
    rw [← Nat.le_div_iff_mul_le pos];omega
  have second : q < (n-1)/d ↔ (q+1)*d ≤ n-1 :=
    Nat.le_div_iff_mul_le pos
  rw [first,second,Nat.succ_mul q,Nat.succ_mul,Nat.succ_mul]
  omega

theorem ramp_length (d q : Nat) : (ramp d q).length = q := by simp [ramp]

theorem front {i : Nat} (lt : i < q) (last : Run) :
    (ramp d q ++ [last]).drop i =
    ⟨(i+1)*d,d⟩ :: (ramp d q ++ [last]).drop (i+1) := by
  have fit : i < (ramp d q).length := by rw [ramp_length];exact lt
  rw [List.drop_eq_getElem_cons (by rw [List.length_append];omega),
    List.getElem_append_left fit]
  simp [ramp]

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands

variable {α : Type} (push : α → Run → α)
    {cap d n : Nat}

theorem remaining (pos : 0 < d) (live : 0 < n) (q : Nat) (s : α)
    (fit : q ≤ periods cap d (n-1)) :
    loop push cap d ((q+1)*d) (n-q*d) s = ((bands cap d n).drop q).foldl push s := by
  have upto := Nat.le_trans (Nat.mul_le_mul_right d fit) (bound cap d (n-1))
  rw [loop,ite_eq_right (by omega : n-q*d ≠ 0)]
  simp only [and_iff_right pos,continue_iff pos]
  split
  next more =>
    have step := remaining pos live (q+1) (push s ⟨(q+1)*d,d⟩) more
    rw [bands,ite_eq_right (Nat.ne_of_gt live)] at step ⊢
    dsimp only at step ⊢
    rw [front more,List.foldl_cons,← step,Nat.succ_mul (q+1),Nat.succ_mul q,
      Nat.sub_add_eq]
  next last =>
    obtain rfl := Nat.le_antisymm fit (Nat.le_of_not_gt last)
    rw [bands,ite_eq_right (Nat.ne_of_gt live)]
    dsimp only
    have done (a : Nat) (z : Run) : (ramp d a ++ [z]).drop a = [z] := by
      conv => lhs;arg 1;rw [← ramp_length d a]
      exact List.drop_left
    rw [done];rfl
termination_by periods cap d (n-1)-q
decreasing_by omega

theorem fold (pos : 0 < d) (cap n : Nat) (s : α) :
    generate push cap d n s = (bands cap d n).foldl push s := by
  by_cases zero : n = 0
  · subst n;rw [generate,loop,ite_eq_left rfl,bands,ite_eq_left rfl];rfl
  · simpa only [generate,Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.sub_zero,List.drop_zero]
      using remaining push pos (Nat.pos_of_ne_zero zero) 0 s
        (Nat.zero_le (periods cap d (n-1)))

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands

def measure (z : Nat × Nat) (r : Run) := (z.1+1,z.2+r.count)

theorem measured (rs : List Run) (s : Nat × Nat) :
    rs.foldl measure s = (s.1+rs.length,s.2+(expand rs).length) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    simp only [measure,expand,List.flatMap_cons,List.length_append,List.length_replicate]
    exact Prod.ext (by dsimp only;omega) (by dsimp only;omega)

theorem units {d : Nat} (pos : 0 < d) (cap n : Nat) :
    generate measure cap d n (0,0) =
      (if n = 0 then 0 else periods cap d (n-1)+1,n) := by
  rw [fold measure pos,measured,size,count]
  simp

end RCompress.LZ.Wave.Shortcut.Bands

namespace RCompress.LZ.Wave.Shortcut.Bands

theorem length {cap d : Nat} (pos : 0 < d) (room : d ≤ cap) (n : Nat) :
    (bands cap d n).length = min (cap/d) (rounds d n) := by
  have live : 1 ≤ cap/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  rw [count,rounds,periods]
  split <;> omega

end RCompress.LZ.Wave.Shortcut.Bands
