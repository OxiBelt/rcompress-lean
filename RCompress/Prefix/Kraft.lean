import RCompress.Core.Reservoir

namespace RCompress.PrefixCode
open Wire

/-- Ordering of code lengths. Within each length the numeric symbols
    are always visited in ascending order. -/
inductive Order where
  | shorterFirst
  | longerFirst
  deriving Repr, DecidableEq, BEq

/-- Scaled Kraft sum of active widths through depth k. Missing symbols
    have width zero and consume no slots. -/
def used (widths : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 * used widths k + widths.count (k+1)

def Fits (widths : List Nat) (depth : Nat) :=
  used widths depth ≤ 2^depth ∧ ∀ w ∈ widths, w ≤ depth

instance (ws : List Nat) (d : Nat) : Decidable (Fits ws d) :=
  decidable_of_iff (used ws d ≤ 2^d ∧ ws.all (· ≤ d) = true) (by simp [Fits,List.all_eq_true])

def base (order : Order) (ws : List Nat) (w : Nat) : Nat :=
  match order with
  | .shorterFirst => used ws w - ws.count w
  | .longerFirst => 2^w - used ws w

def numeral (order : Order) (ws : List Nat) (i w : Nat) :=
  base order ws w + (ws.take i).count w

def Present (ws : List Nat) (i w : Nat) := ws[i]? = some w ∧ 0 < w

variable {ws : List Nat} {depth i j w v : Nat} {order : Order}

theorem scaled (ws : List Nat) (le : w ≤ v) :
    used ws w * 2^(v-w) ≤ used ws v := by
  induction v with
  | zero => simp [show w = 0 by omega]
  | succ v ih =>
    by_cases h : w = v+1
    · simp [h]
    · have prev := ih (by omega)
      rw [show v+1-w = v-w+1 by omega, Nat.pow_succ _ (v-w), ← Nat.mul_assoc,
        used]
      omega

theorem before_next (ws : List Nat) (lt : w < v) :
    used ws w * 2^(v-w) + ws.count v ≤ used ws v := by
  cases v with
  | zero => omega
  | succ v =>
    have prev := scaled ws (show w ≤ v by omega)
    rw [show v+1-w = v-w+1 by omega, Nat.pow_succ _ (v-w), ← Nat.mul_assoc, used]
    omega

theorem Fits.level (valid : Fits ws depth) (le : w ≤ depth) : used ws w ≤ 2^w := by
  have bound := Nat.le_trans (scaled ws le) valid.1
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (depth-w))
  rwa [Nat.mul_comm (2^w), Nat.pow_sub_mul_pow _ le]

theorem Present.depth_le (h : Present ws i w) (valid : Fits ws depth) : w ≤ depth :=
  valid.2 _ (List.mem_of_getElem? h.1)

theorem Present.rank_lt (h : Present ws i w) : (ws.take i).count w < ws.count w := by
  have le := (List.take_sublist (i+1) ws).count_le w
  rw [List.take_add_one,h.1] at le
  simp at le
  omega

theorem Present.rank_order (h : Present ws i w) (lt : i < j) :
    (ws.take i).count w < (ws.take j).count w := by
  have le := (List.take_sublist_take_left (l := ws) lt).count_le w
  rw [List.take_add_one,h.1] at le
  simp at le
  omega

theorem Present.rank_unique (a : Present ws i w) (b : Present ws j w)
    (eq : numeral order ws i w = numeral order ws j w) : i = j := by
  unfold numeral at eq
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := a.rank_order h; omega
  · exact h
  · have := b.rank_order h; omega

theorem count_le (ws : List Nat) (pos : 0 < w) : ws.count w ≤ used ws w := by
  cases w with
  | zero => omega
  | succ w => rw [used]; omega

theorem numeral_fits (o : Order) (valid : Fits ws depth) (h : Present ws i w) :
    numeral o ws i w < 2^w := by
  have := h.rank_lt
  have := count_le ws h.2
  have := valid.level (h.depth_le valid)
  cases o <;> simp only [numeral,base] <;> omega

theorem gap (valid : Fits ws depth) (a : Present ws i w) (b : Present ws j v) (lt : w < v) :
    (numeral .shorterFirst ws i w + 1) * 2^(v-w) ≤ numeral .shorterFirst ws j v ∧
    numeral .longerFirst ws j v < numeral .longerFirst ws i w * 2^(v-w) := by
  have scalar := before_next ws lt
  have upper := valid.level (a.depth_le valid)
  have upper' := valid.level (b.depth_le valid)
  have := a.rank_lt
  have := b.rank_lt
  have := count_le ws a.2
  constructor
  · have le : numeral .shorterFirst ws i w + 1 ≤ used ws w := by
      simp only [numeral,base]
      omega
    have := Nat.mul_le_mul_right (2^(v-w)) le
    simp only [numeral,base] at *
    omega
  · have le : 2^w ≤ numeral .longerFirst ws i w + used ws w := by
      simp only [numeral,base]; omega
    have bound := Nat.mul_le_mul_right (2^(v-w)) le
    rw [Nat.mul_comm (2^w),Nat.pow_sub_mul_pow _ (Nat.le_of_lt lt), Nat.add_mul] at bound
    simp only [numeral,base] at *
    omega

theorem prefix_range {a b : Bits} {x y : Nat} (one : Prefix w x a) (two : Prefix v y b)
    (pre : List.IsPrefix a b) :
    x * 2^(v-w) ≤ y ∧ y < (x+1) * 2^(v-w) := by
  obtain ⟨suffix,rfl⟩ := pre
  obtain ⟨rfl,rfl⟩ := one
  obtain ⟨rfl,rfl⟩ := two
  rw [List.reverse_append,List.length_append,Nat.add_sub_cancel,value_append,
    Nat.succ_mul,Nat.mul_comm _ (2^suffix.reverse.length)]
  have := value_bound suffix.reverse
  omega

def Shape (o : Order) (ws : List Nat) (i : Nat) (bs : Bits) : Prop :=
  ∃ w, Present ws i w ∧ Prefix w (numeral o ws i w) bs

theorem prefix_free {a b : Bits} (ok : Fits ws depth) (one : Shape order ws i a)
    (two : Shape order ws j b) (pre : List.IsPrefix a b) : i = j ∧ a = b := by
  obtain ⟨w,pi,first⟩ := one
  obtain ⟨v,pj,second⟩ := two
  have len : a.length = w := by simpa using first.1
  have len' : b.length = v := by simpa using second.1
  have before := pre.length_le
  have relation := prefix_range first second pre
  by_cases lt : w < v
  · have gap' := gap ok pi pj lt
    cases order <;> omega
  · have eq : w = v := by omega
    rw [← eq] at pj relation
    simp only [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at relation
    exact ⟨pi.rank_unique (order := order) pj (by omega),pre.eq_of_length (by omega)⟩

end RCompress.PrefixCode
