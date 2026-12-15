import RCompress.Prefix.FilledBid

namespace RCompress.Dyadic

/-- Positive later prices must divide all earlier prices. Zero
    stands for an optional empty move and is always accepted. -/
def Allowed (a b : Nat) := b = 0 ∨ b ∣ a

def Chain (xs : List Nat) := xs.Pairwise Allowed

def left : List Nat → Nat → Nat
  | [],k => k
  | x::xs,k => if x ≤ k then left xs (k-x) else left xs k

def take : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,k => if x ≤ k then x::take xs (k-x) else take xs k

variable {xs : List Nat}

theorem selected (xs : List Nat) (k : Nat) :
    (take xs k).Sublist xs ∧ (take xs k).sum + left xs k = k := by
  induction xs generalizing k with
  | nil => simp [take,left]
  | cons x xs ih =>
    rw [take,left]
    split
    next le =>
      obtain ⟨sub,eq⟩ := ih (k-x)
      exact ⟨sub.cons_cons _,by rw [List.sum_cons];omega⟩
    next => exact ⟨(ih k).1.cons _,(ih k).2⟩

theorem bounds (xs : List Nat) (k : Nat) :
    left xs k ≤ k ∧ (take xs k).sum ≤ k := by
  have := (selected xs k).2
  omega

end RCompress.Dyadic


namespace RCompress.Dyadic

/-- Extra capacity may increase residue, but a whole multiple
    of all remaining denominations cannot reduce it. -/
theorem shift {xs : List Nat} (ordered : Chain xs) (k : Nat)
    {m : Nat} (all : ∀ d ∈ xs, Allowed m d) :
    left xs k ≤ left xs (k+m) := by
  induction xs generalizing k m with
  | nil => exact Nat.le_add_right ..
  | cons x xs ih =>
    obtain ⟨divides,rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp all
    rw [left,left]
    by_cases fits : x ≤ k
    · rw [ite_eq_left fits,ite_eq_left (by omega : x ≤ k+m),show k+m-x = k-x+m by omega]
      exact ih rest _ tail
    · rw [ite_eq_right fits]
      split
      next affordable =>
        have enough : x ≤ m := by
          by_cases pos : 0 < m
          · exact Nat.le_of_dvd pos (hit.resolve_left (by omega))
          · omega
        rw [show k+m-x = k+(m-x) by omega]
        apply ih rest
        intro d mem
        by_cases zero : d = 0
        · exact Or.inl zero
        · exact Or.inr (Nat.dvd_sub ((tail d mem).resolve_left zero)
            ((divides d mem).resolve_left zero))
      next => exact ih rest _ tail

end RCompress.Dyadic


namespace RCompress.Dyadic

variable {xs ys : List Nat} {k : Nat}

theorem minimal (sub : ys.Sublist xs) (ordered : Chain xs) (fit : ys.sum ≤ k) :
    left xs k ≤ k-ys.sum := by
  induction sub generalizing k with
  | slnil => simp [left]
  | @cons _ xs x _ ih =>
    obtain ⟨parts,tail⟩ := List.pairwise_cons.mp ordered
    have best := ih tail fit
    rw [left]
    split
    next le =>
      have extra := shift (xs := xs) tail (k-x) (m := x) parts
      rw [Nat.sub_add_cancel le] at extra
      exact Nat.le_trans extra best
    next => exact best
  | cons_cons x _ ih =>
    have later := (List.pairwise_cons.mp ordered).2
    rw [List.sum_cons] at fit ⊢
    rw [left,ite_eq_left (by omega : x ≤ k),← Nat.sub_sub]
    exact ih later (by omega)

theorem optimal (ordered : Chain xs) (sub : ys.Sublist xs) (fit : ys.sum ≤ k) :
    ys.sum ≤ (take xs k).sum := by
  have := minimal sub ordered fit
  have := (selected xs k).2
  omega

theorem exact (ordered : Chain xs) (k : Nat) :
    left xs k = 0 ↔ ∃ sub : List Nat, sub.Sublist xs ∧ sub.sum = k := by
  constructor
  · intro tight
    obtain ⟨ok,eq⟩ := selected xs k
    exact ⟨_,ok,by omega⟩
  · rintro ⟨v,chosen,rfl⟩
    have := minimal chosen ordered (Nat.le_refl _)
    omega

theorem arbitrary_order_fails :
    left [1,2] 2 = 1 ∧ [2].Sublist [1,2] ∧ left [2,1] 2 = 0 :=
  ⟨rfl,(List.Sublist.refl _).cons _,rfl⟩

end RCompress.Dyadic


namespace RCompress.PrefixCode.Bid

def stakes (b p : Nat) (xs : List Nat) := xs.map (rebate b p)

variable {b p f g : Nat} {xs : List Nat}

theorem amount (depth : 0 < b) (live : 0 < f) (moved : 0 < rebate b p f) :
    rebate b p f = 2^(b-choose b (p+1) f) := by
  have differs : choose b p f ≠ choose b (p+1) f := by
    intro eq
    rw [rebate,eq] at moved;omega
  have step := (crossing depth live differs).1
  have hi := (bounds depth (p+1) f).2
  have twice := Dual.twice (show choose b p f < b by omega)
  rw [← step] at twice
  change rebate b p f = Dual.slots b (choose b (p+1) f)
  unfold rebate;omega

theorem divides (depth : 0 < b) (a : 0 < f) (c : 0 < g) (ordered : g ≤ f) :
    Dyadic.Allowed (rebate b p f) (rebate b p g) := by
  by_cases zero : rebate b p g = 0
  · exact .inl zero
  right
  by_cases none : rebate b p f = 0
  · rw [none];exact Nat.dvd_zero _
  have x := value depth a (Nat.pos_of_ne_zero none)
  have y := value depth c (Nat.pos_of_ne_zero zero)
  have high : rebate b p g ≤ rebate b p f :=
    Nat.le_of_mul_le_mul_left (by rw [x,y];exact Nat.mul_le_mul_left _ ordered) (Nat.succ_pos p)
  rw [amount depth a (Nat.pos_of_ne_zero none),amount depth c (Nat.pos_of_ne_zero zero)] at high ⊢
  exact Nat.pow_dvd_pow _ (Nat.le_of_not_gt fun lt =>
    Nat.not_lt_of_le high (Nat.pow_lt_pow_right (by decide) lt))

theorem chain (depth : 0 < b) (pos : Positive xs)
    (descending : xs.Pairwise (· ≥ ·)) (p : Nat) : Dyadic.Chain (stakes b p xs) := by
  rw [Dyadic.Chain,stakes,List.pairwise_map]
  exact descending.imp_of_mem fun x y high => divides depth (pos _ x) (pos _ y) high

theorem remains (b p room : Nat) (xs : List Nat) :
    (mix b p xs room).gap = Dyadic.left (stakes b p xs) room := by
  induction xs generalizing room with
  | nil => rfl
  | cons f fs ih =>
    rw [mix,stakes,List.map_cons,Dyadic.left]
    split <;> exact ih _

end RCompress.PrefixCode.Bid


namespace RCompress.PrefixCode.Bid

variable {xs ys : List Nat} {b p room : Nat}

theorem best_residual (depth : 0 < b) (pos : Positive xs)
    (descending : xs.Pairwise (· ≥ ·))
    (sub : ys.Sublist (stakes b p xs)) (legal : ys.sum ≤ room) :
    (mix b p xs room).gap ≤ room - ys.sum := by
  rw [remains];exact Dyadic.minimal sub (chain depth pos descending p) legal

theorem across_orders (depth : 0 < b) (pos : Positive xs)
    (descending : xs.Pairwise (· ≥ ·)) (order : xs.Perm ys) (p room : Nat) :
    (mix b p xs room).gap ≤ (mix b p ys room).gap := by
  have eq : (stakes b p ys).Perm (stakes b p xs) := order.symm.map _
  obtain ⟨picked,price⟩ := Dyadic.selected (stakes b p ys) room
  obtain ⟨us,same,sub⟩ := List.exists_perm_sublist picked eq
  have budget := same.sum_nat
  have legal : us.sum ≤ room := by omega
  have best := best_residual depth pos descending sub legal
  rw [remains b p room ys]
  omega

theorem exact_subset (src : Source b xs) (descending : xs.Pairwise (· ≥ ·))
    (active : price b xs = p+1) :
    (first b xs).gap = 0 ↔
      ∃ sub : List Nat, sub.Sublist (stakes b p xs) ∧ sub.sum = 2^b-need b (p+1) xs := by
  rw [first,active]
  change (mix b p xs (2^b-need b (p+1) xs)).gap = 0 ↔ _
  rw [remains]
  exact Dyadic.exact (chain src.depth src.weights descending p) _

end RCompress.PrefixCode.Bid
