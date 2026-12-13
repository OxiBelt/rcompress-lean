import RCompress.Spec.CycleLabel

namespace RCompress.LZ.Rotate

def reuse (w d n c y : Nat) := decide (label w d (n + logical w c y) = y)

def kept (w d n c : Nat) := (List.range w).countP (reuse w d n c)

def cost (w d n c : Nat) := w - kept w d n c

def first (w d n c : Nat) :=
  if c = n then c else if c < n ∧ c%d = n%d then max c (w-d) else w

def last (w d n c : Nat) :=
  if c%d = (n+w)%d then w-d else w

variable {w d n c y : Nat}

theorem before (pos : 0 < d) (lo : c ≤ y) (room : y < w) :
    reuse w d n c y ↔ first w d n c ≤ y := by
  rw [reuse,decide_eq_true_eq,logical,ite_eq_left lo,congruent pos room]
  have eq : (n+(y-c))%d = y%d ↔ c%d = n%d := by
    rw [eq_comm,← shift d c n (y-c),Nat.add_sub_of_le lo]
  rw [eq,first]
  split <;> first | omega | split <;> omega

theorem after (pos : 0 < d) (cur : c < w) (hi : y < c) :
    reuse w d n c y ↔ last w d n c ≤ y := by
  rw [reuse,decide_eq_true_eq,logical,ite_eq_right (by omega : ¬ c ≤ y),congruent pos (by omega)]
  have eq : (n+(w+y-c))%d = y%d ↔ c%d = (n+w)%d := by
    rw [eq_comm,← shift d c (n+w) y,← shift d y (n+(w+y-c)) c,
      show c+y = y+c by omega,show n+w+y = n+(w+y-c)+c by omega]
  rw [eq,last];split <;> omega

theorem interval {p : Nat → Bool} (start count bound : Nat)
    (test : ∀ y, start ≤ y → y < start+count → (p y ↔ bound ≤ y)) :
    (List.range' start count).countP p = start+count-max start bound := by
  induction count generalizing start with
  | zero => simp;omega
  | succ n ih =>
    have head := test start (Nat.le_refl _) (by omega)
    have tail := ih (start+1) (by intros;apply test <;> omega)
    simp only [List.range'_succ,List.countP_cons,tail,head];split <;> omega

theorem formula (pos : 0 < d) (cur : c < w) :
    kept w d n c = (c-last w d n c)+(w-first w d n c) := by
  have left := interval 0 c (last w d n c) (p := reuse w d n c)
    (fun y _ h => after pos cur (by omega))
  have right := interval c (w-c) (first w d n c) (p := reuse w d n c)
    (fun y low h => before pos low (by omega))
  have parts : List.range w = List.range' 0 c ++ List.range' c (w-c) := by
    have eq := List.range'_append_1 (s := 0) (m := c) (n := w-c)
    rw [Nat.zero_add,Nat.add_sub_of_le (Nat.le_of_lt cur)] at eq
    exact List.range_eq_range'.trans eq.symm
  have bound : c ≤ first w d n c := by unfold first;split <;> first | omega | split <;> omega
  rw [kept,parts,List.countP_append,left,right];omega

end RCompress.LZ.Rotate
