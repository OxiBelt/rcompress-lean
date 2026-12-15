import RCompress.Formats.Deflate.DBatchModel

namespace RCompress.Deflate.Describe.Pulse.JointKey.Zero

def prices (k : Nat) := ((List.range k).map (·+1)).reverse

theorem at_next (k : Nat) : prices (k+1) = (k+1) :: prices k := by
  simp [prices,List.range_succ]

def small (xs : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => xs.count (k+1) :: small xs k

def subtotal (xs : List Nat) (k : Nat) := (xs.filter (· ≤ k)).sum

theorem add (xs : List Nat) (k : Nat) :
    subtotal xs (k+1) = xs.count (k+1) * (k+1) + subtotal xs k := by
  induction xs with
  | nil => simp [subtotal]
  | cons x xs ih =>
    unfold subtotal at ih ⊢
    by_cases eq : x = k+1
    · subst x
      simp [ih,Nat.succ_mul];omega
    · by_cases low : x ≤ k
      · simp [eq,ih,low,Nat.le_succ_of_le low]
        omega
      · have high : ¬x ≤ k+1 := by omega
        simp [eq,ih,low,high]

theorem short (xs : List Nat) (k : Nat) :
    Weighted.Fits (prices k) (subtotal xs k) (small xs k) := by
  induction k with
  | zero => exact trivial
  | succ k ih =>
    have one : Weighted.cost (k+1) = k+1 := Nat.max_eq_right (by omega)
    rw [at_next,small,Weighted.Fits,add,one,Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right ..,ih⟩

theorem recorded {xs ys : List Nat} {k : Nat} (eq : small xs k = small ys k)
    (m : Nat) (pos : 0 < m) (le : m ≤ k) : xs.count m = ys.count m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [small,small,List.cons.injEq] at eq
    by_cases last : m = k+1
    · rw [last,eq.1]
    · exact ih eq.2 (by omega)

end RCompress.Deflate.Describe.Pulse.JointKey.Zero

namespace RCompress.Deflate.Describe.Pulse.JointKey.Zero

def gaps : Nat → List Nat → List Nat
  | _,[] => []
  | b,x::xs => (x-b) :: gaps x xs

def expand : Nat → List Nat → List Nat
  | _,[] => []
  | b,x::xs => (b+x) :: expand (b+x) xs

variable {xs : List Nat} {b : Nat}

theorem offsets (b : Nat) (xs : List Nat) : (gaps b xs).length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons y ys ih => rw [gaps,List.length_cons,ih,List.length_cons]

theorem long (sorted : xs.Pairwise (· ≤ ·)) (le : ∀ y ∈ xs, b ≤ y) :
    b*xs.length ≤ xs.sum ∧
      Weighted.Fits (prices xs.length) (xs.sum-b*xs.length) (gaps b xs) ∧
      expand b (gaps b xs) = xs := by
  induction xs generalizing b with
  | nil => exact ⟨by simp,trivial,rfl⟩
  | cons x xs ih =>
    obtain ⟨prev,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨bound,ok,eq⟩ := ih tail prev
    have small := le _ (List.mem_cons_self ..)
    have cap := Nat.mul_le_mul_right xs.length small
    have amount : (x-b) * Weighted.cost (xs.length+1) =
        x*xs.length-b*xs.length + (x-b) := by
      rw [Weighted.cost,Nat.max_eq_right (by omega),Nat.mul_succ,Nat.sub_mul]
    rw [List.length_cons,List.sum_cons,Nat.mul_succ,gaps,at_next,Weighted.Fits,amount,
      expand,Nat.add_sub_of_le small,eq]
    refine ⟨by omega,⟨by omega,?_⟩,rfl⟩
    rwa [show x + xs.sum - (b*xs.length+b) -
      (x*xs.length-b*xs.length+(x-b)) = xs.sum-x*xs.length by omega]

end RCompress.Deflate.Describe.Pulse.JointKey.Zero

namespace RCompress.Deflate.Describe.Pulse.JointKey.Zero

def above (xs : List Nat) := xs.filter (fun k => !(decide (k ≤ 17)))

def tall (xs : List Nat) := (above xs).mergeSort (fun a b => decide (a ≤ b))

def weights (p : Nat) := prices p ++ prices 17

def coords (xs : List Nat) := gaps 18 (tall xs) ++ small xs 17

theorem perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem preserved (xs : List Nat) : (tall xs).Perm (above xs) :=
  List.mergeSort_perm ..

theorem total (xs : List Nat) : subtotal xs 17 + (tall xs).sum = xs.sum := by
  rw [perm (preserved xs)]
  have eq := perm (List.filter_append_perm (fun k : Nat => decide (k ≤ 17)) xs)
  rwa [List.sum_append] at eq

theorem requirements (xs : List Nat) :
    18*(tall xs).length ≤ (tall xs).sum ∧
    Weighted.Fits (prices (tall xs).length) ((tall xs).sum-18*(tall xs).length)
      (gaps 18 (tall xs)) ∧ expand 18 (gaps 18 (tall xs)) = tall xs := by
  apply long
  · have ok := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp;omega) (by simp;omega) (above xs)
    simpa only [tall,decide_eq_true_eq] using ok
  · intro y mem
    have := (preserved xs).mem_iff.mp mem
    simp [above] at this
    omega

theorem valid (xs : List Nat) :
    18*(tall xs).length ≤ xs.sum ∧
    Weighted.Fits (weights (tall xs).length) (xs.sum-18*(tall xs).length) (coords xs) := by
  have charge := total xs
  obtain ⟨cap,ok,_⟩ := requirements xs
  refine ⟨by omega,?_⟩
  rw [show xs.sum-18*(tall xs).length =
      (tall xs).sum-18*(tall xs).length+subtotal xs 17 by omega]
  exact Weighted.append ok (short xs 17)

end RCompress.Deflate.Describe.Pulse.JointKey.Zero

namespace RCompress.Deflate.Describe.Pulse.JointKey.Zero
open Joint

theorem equivalent {xs ys : List Nat} (x : ∀ a ∈ xs, 0 < a) (y : ∀ a ∈ ys, 0 < a) :
    (tall xs).length = (tall ys).length ∧ coords xs = coords ys ↔ xs.Perm ys := by
  constructor
  · rintro ⟨len,equal⟩
    obtain ⟨front,rest⟩ := Weighted.separate equal (by rw [offsets,offsets,len])
    apply List.perm_iff_count.mpr
    intro a
    by_cases empty : a = 0
    · subst a
      rw [List.count_eq_zero_of_not_mem (fun h => Nat.lt_irrefl _ (x _ h)),
        List.count_eq_zero_of_not_mem (fun h => Nat.lt_irrefl _ (y _ h))]
    by_cases low : a ≤ 17
    · exact recorded rest _ (by omega) low
    have same : tall xs = tall ys := by
      rw [← (requirements xs).2.2,front,(requirements ys).2.2]
    have seen : (above xs).Perm (above ys) :=
      (preserved xs).symm.trans (same ▸ preserved ys)
    have ok := seen.count_eq a
    unfold above at ok
    rwa [List.count_filter (by simp [low]),List.count_filter (by simp [low])] at ok
  · intro perm
    have same : tall xs = tall ys := by
      have ordered (l : List Nat) : (tall l).Pairwise (· ≤ ·) := by
        have ok := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
          (by simp;omega) (by simp;omega) (above l)
        simpa only [tall,decide_eq_true_eq] using ok
      have hit : (above xs).Perm (above ys) := perm.filter _
      exact List.Perm.eq_of_pairwise (le := (· ≤ · : Nat → Nat → Prop))
        (fun _ _ _ _ => Nat.le_antisymm) (ordered _) (ordered _)
        ((preserved xs).trans (hit.trans (preserved ys).symm))
    have smallEq (k : Nat) : small xs k = small ys k := by
      induction k with
      | zero => rfl
      | succ n ih => rw [small,small,perm.count_eq,ih]
    simp only [coords,same,smallEq,and_self]

def lengths (bs : List Batch) := (group bs 0).map Batch.size

theorem live (bs : List Batch) : ∀ n ∈ lengths bs, 0 < n := by
  intro n mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.zero_lt_succ _

theorem restore (bs : List Batch) :
    (lengths bs).map (fun n => Batch.mk 0 (n-1)) = group bs 0 := by
  rw [lengths,List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro b mem
  have zero : b.value = 0 := beq_iff_eq.mp (List.mem_filter.mp mem).2
  cases b;simp_all [Batch.size]

theorem exact (a b : List Batch) :
    (tall (lengths a)).length = (tall (lengths b)).length ∧ coords (lengths a) = coords (lengths b) ↔
      (group a 0).Perm (group b 0) := by
  rw [equivalent (live a) (live b)]
  constructor
  · intro perm
    have equal := perm.map (fun n => Batch.mk 0 (n-1))
    rwa [restore,restore] at equal
  · intro perm;exact perm.map _

end RCompress.Deflate.Describe.Pulse.JointKey.Zero

namespace RCompress.Deflate.Describe.Pulse.JointKey.Zero

def runs : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (runs n).flatMap fun xs => [1,2,3,9,17,18,19,32,60].map (· :: xs)

def sample (n : Nat) :=
  if n ≤ 5 then runs n else
    (List.range 13).map fun r => (18+r) :: List.replicate 16 18

theorem extreme :
    (tall (List.replicate 17 18)).length = 17 ∧
    (List.replicate 17 18).sum ≤ 318 ∧
    (List.replicate 18 18).sum > 318 := by
  rw [(preserved _).length_eq]
  decide +kernel

theorem collision : coords [17,18] = coords [18,17] ∧
    coords [1,17] ≠ coords [18] := by decide +kernel

end RCompress.Deflate.Describe.Pulse.JointKey.Zero
