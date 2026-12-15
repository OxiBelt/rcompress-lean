import RCompress.Algorithms.Waves.ShortcutIndices

namespace RCompress.LZ.Wave.Shortcut

def seedDistance (d i : Nat) := (i/d+1)*d
def ceiling (cap d : Nat) := max d (cap/d*d)
def need (w n d : Nat) :=
  if min w n ≤ d then 0 else seedDistance d (min w n-1)

variable {cap d i n w : Nat}

theorem direct_bound (pos : 0 < d) (i : Nat) :
    i < seedDistance d i ∧ seedDistance d i ≤ i+d := by
  have le := Nat.div_mul_le_self i d
  have lt := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (i/d))
  rw [seedDistance,Nat.succ_mul]
  rw [Nat.succ_mul] at lt
  omega

theorem whole (cap d i : Nat) :
    offset cap d i = min (ceiling cap d) (seedDistance d i) := by
  rw [offset,periods,seedDistance,ceiling]
  cases cap/d with
  | zero =>
    have le := Nat.le_mul_of_pos_left d (Nat.succ_pos (i/d))
    simp [Nat.min_eq_left le]
  | succ q =>
    have le := Nat.le_mul_of_pos_left d (Nat.succ_pos q)
    rw [Nat.max_eq_right le,Nat.succ_sub_one]
    by_cases h : q ≤ i/d
    · rw [Nat.min_eq_left h,Nat.min_eq_left (Nat.mul_le_mul_right d (Nat.succ_le_succ h))]
    · have h' := Nat.le_of_not_ge h
      rw [Nat.min_eq_right h',Nat.min_eq_right (Nat.mul_le_mul_right d (Nat.succ_le_succ h'))]

theorem fit (pos : 0 < d) (cap e : Nat) :
    e ≤ ceiling cap d ↔ (if e ≤ d then 0 else seedDistance d (e-1)) ≤ cap := by
  by_cases short : e ≤ d
  · rw [ite_eq_left short]
    exact iff_of_true (Nat.le_trans short (Nat.le_max_left ..)) (Nat.zero_le _)
  · rw [ite_eq_right short,seedDistance,ceiling]
    have h : (e-1)/d < cap/d ↔ e-1 < cap/d*d :=
      Nat.div_lt_iff_lt_mul pos
    rw [← Nat.le_div_iff_mul_le pos];omega

theorem window {x : Nat} (pos : 0 < d) (inside : i < x)
    (covered : x ≤ ceiling cap d) : seedDistance d i ≤ ceiling cap d := by
  by_cases le : i < d
  · rw [seedDistance,Nat.div_eq_of_lt le,Nat.zero_add,Nat.one_mul];exact Nat.le_max_left ..
  · rw [ceiling] at covered
    have sufficient : i < cap/d*d := by omega
    have room := (Nat.div_lt_iff_lt_mul pos).mpr sufficient
    exact Nat.le_trans (Nat.mul_le_mul_right d (show i/d+1 ≤ cap/d from room)) (Nat.le_max_right ..)

theorem sameIndex (pos : 0 < d) :
    (∀ i, i < n → min w (offset cap d i) = min w (seedDistance d i)) ↔ need w n d ≤ cap := by
  rw [need,← fit pos]
  constructor
  · intro eq
    by_cases empty : n = 0
    · omega
    · have last := eq (n-1) (by omega)
      have := (direct_bound pos (n-1)).1
      rw [whole] at last
      omega
  · intro covered k inside
    rw [whole]
    by_cases le : w ≤ ceiling cap d
    · omega
    · have h := window (x := n) pos inside (show n ≤ ceiling cap d by omega)
      rw [Nat.min_eq_right h]

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {w n d cap : Nat}

theorem direct_iff (pos : 0 < d) :
    Resolved (copy cap d (min w n)) 1 ↔ need w n d ≤ cap := by
  rw [need,← fit pos]
  generalize min w n = z
  rw [Resolved,copySize]
  have law (j : Nat) (le : j < z) :
      ancestor (copy cap d z) 1 (j+1) = j+1-offset cap d j := by
    change parent _ (j+1) = _
    rw [parent,copy,List.getElem?_map,List.getElem?_range le];rfl
  constructor
  · intro solved
    cases z with
    | zero => exact Nat.zero_le _
    | succ i =>
      have hit := solved _ (Nat.le_refl _)
      rw [law i (Nat.lt_succ_self _),whole] at hit
      omega
  · intro le i hi
    cases i with
    | zero => rfl
    | succ j =>
      have := (direct_bound pos j).1
      rw [law j hi,whole];omega

theorem sufficient (w n d : Nat) : need w n d ≤ 2*w-2 := by
  rw [need]
  split
  · exact Nat.zero_le _
  next short =>
    by_cases pos : 0 < d
    · have := (direct_bound pos (min w n-1)).2
      omega
    · rw [seedDistance,show d = 0 by omega,Nat.mul_zero];omega

theorem tight (w cap : Nat) :
    (∀ d, 0 < d → Resolved (copy cap d w) 1) ↔ 2*w-2 ≤ cap := by
  constructor
  · intro all
    by_cases larger : 1 < w
    · have h := (direct_iff (w := w) (n := w) (cap := cap) (d := w-1)
        (by omega)).mp (by rw [Nat.min_self];exact all _ (by omega))
      rw [need,Nat.min_self,ite_eq_right (by omega),seedDistance,
        Nat.div_self (by omega : 0 < w-1)] at h
      omega
    · omega
  · intro ok d pos
    have h := (direct_iff (w := w) (n := w) pos).mpr (Nat.le_trans (sufficient ..) ok)
    rwa [Nat.min_self] at h

end RCompress.LZ.Wave.Shortcut

namespace RCompress.LZ.Wave.Shortcut

variable {w a b d n : Nat} {ts : List Token} {menu : List Mode} {steps : List Task}

theorem copyStable (left : need w n d ≤ a) (right : need w n d ≤ b) :
    (copy a d n).map (clip w) = (copy b d n).map (clip w) := by
  rw [copy,copy,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i mem
  have valid := List.mem_range.mp mem
  change Op.back (min w (offset a d i)) = Op.back (min w (offset b d i))
  by_cases pos : 0 < d
  · rw [(sameIndex pos).mpr left i valid,(sameIndex pos).mpr right i valid]
  · rw [show d = 0 by omega]
    simp [offset]

def enough (w : Nat) : Token → Nat
  | .lit _ => 0
  | .copy d n => need w n d

def reduced (w cap : Nat) (ts : List Token) :=
  ts.flatMap fun t => spell (min cap (enough w t)) t

theorem stable (w a : Nat) (ts : List Token) :
    (reduced w a ts).map (clip w) = (program a ts).map (clip w) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [reduced,List.flatMap_cons,List.map_append,program,List.flatMap_cons,List.map_append]
    rw [reduced,program] at ih
    rw [ih]
    by_cases small : a ≤ enough w x
    · rw [Nat.min_eq_left small]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge small)]
      cases x with
      | lit => rfl
      | copy d n => rw [spell,spell,enough,copyStable (Nat.le_refl _) (Nat.le_of_not_ge small)]

theorem preserved (cap : ∀ m ∈ menu, m.width ≤ w) :
    Schedule menu (reduced w a ts) steps ↔ Schedule menu (program a ts) steps :=
  schedules (stable ..) cap

theorem bytes {p : Limits} {h v : Bytes} (valid : Expands p h ts v) (w a : Nat) :
    execute h (reduced w a ts) = some v := by
  induction valid with
  | nil => rfl
  | cons first _ ih =>
    rw [reduced,List.flatMap_cons,append,step _ first,Option.bind_eq_bind,Option.bind_some]
    rw [reduced] at ih
    simp [ih]

theorem limited (w a : Nat) (t : Token) :
    min a (enough w t) ≤ min a (2*w-2) := by
  cases t with
  | lit => simp [enough]
  | copy d n => rw [enough];have := sufficient w n d;omega

end RCompress.LZ.Wave.Shortcut
