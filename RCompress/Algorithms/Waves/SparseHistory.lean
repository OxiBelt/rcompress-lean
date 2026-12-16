import RCompress.Algorithms.Waves.BlankRanges

namespace RCompress.LZ.Wave.Local.Skip.Cache
variable {α : Type}

/-- At time t the newest inserted row is F t. Unread capacity is unconstrained. -/
structure Holds (q : Cache α) (w t : Nat) (F : Nat → List α) : Prop where
  size : q.rows.size = w
  space : q.marks < 2^w
  read : ∀ d, 0 < d → d ≤ w → d ≤ t → q.read t d = F (t+1-d)

variable {w t : Nat} {q : Cache α} {F : Nat → List α}

theorem initial (w : Nat) (F : Nat → List α) : (init w).Holds w 0 F := by
  refine ⟨Array.size_replicate,Nat.two_pow_pos _,?_⟩
  intro d low _ high;omega

theorem Holds.push (h : q.Holds w t F) {v : List α} (eq : v = F (t+1)) :
    (q.put t v).Holds w (t+1) F := by
  refine ⟨(q.fixed ..).trans h.size,by rw [← h.size];exact q.space ..,?_⟩
  intro d lo hi seen
  cases d with
  | zero => omega
  | succ d =>
    by_cases fresh : d = 0
    · subst d
      rw [recent _ _ _ (by rw [h.size];omega),Nat.add_sub_cancel]
      exact eq
    · rw [previous _ _ _ (by omega) (by omega) (by rw [h.size];omega),
        Nat.succ_sub_succ_eq_sub]
      exact h.read d (by omega) (by omega) (by omega)

theorem Holds.jump (h : q.Holds w t F) {k : Nat}
    (empty : ∀ j < k, F (t+j+1) = []) : (q.blank k).Holds w (t+k) F := by
  induction k with
  | zero =>
    rw [q.nil (by rw [h.size];exact h.space)]
    exact h
  | succ k ih =>
    rw [q.succ k (t+k),Nat.add_succ]
    exact (ih (fun j lt => empty j (by omega))).push (empty k (by omega)).symm

theorem Holds.absent (h : q.Holds w t F) {d : Nat}
    (pos : 0 < d) (room : d ≤ w) (seen : d ≤ t) (silent : ¬q.live d) :
    F (t+1-d) = [] := by
  rw [← h.read d pos room seen,Cache.read,ite_eq_right silent]

end RCompress.LZ.Wave.Local.Skip.Cache
