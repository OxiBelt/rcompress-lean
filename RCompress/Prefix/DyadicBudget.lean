import RCompress.Prefix.DyadicOrder
import RCompress.Prefix.Histogram

namespace RCompress.Dyadic

def lines (bins : List Nat) : Nat → List Nat
  | 0 => []
  | i+1 => List.replicate (PrefixCode.width bins i) i ++ lines bins i

variable {xs bins : List Nat} {n j : Nat}

theorem count_lines (bins : List Nat) (n j : Nat) :
    (lines bins n).count j = if j < n then PrefixCode.width bins j else 0 := by
  induction n with
  | zero => simp [lines]
  | succ n ih =>
    rw [lines,List.count_append,List.count_replicate,ih]
    by_cases eq : n = j
    · subst n;simp
    · simp [eq];split <;> split <;> omega

theorem bounded (hit : j ∈ lines bins n) : j < n := by
  have live := List.count_pos_iff.mpr hit
  rw [count_lines] at live
  split at live
  next h => exact h
  next => contradiction

theorem all (cap : ∀ i ∈ xs, i < n) :
    (lines (PrefixCode.histogram n xs) n).Perm xs := by
  apply List.perm_iff_count.mpr
  intro i
  rw [count_lines]
  split
  next lt => exact PrefixCode.frequency _ lt
  next no => exact (List.count_eq_zero.mpr (fun mem => no (cap i mem))).symm

def value (i : Nat) := 2^i
def live (xs : List Nat) := xs.filter (fun x => x != 0)
def events (xs : List Nat) := (live xs).map Nat.log2
def buckets (n : Nat) (xs : List Nat) := PrefixCode.histogram n (events xs)

def Range (n : Nat) (xs : List Nat) :=
  ∀ k ∈ xs, k ≠ 0 → ∃ i < n, k = value i

theorem recover (cap : Range n xs) :
    ((lines (buckets n xs) n).map value).Perm (live xs) := by
  have room : ∀ i ∈ events xs, i < n := by
    intro i mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,ok,eq⟩ := cap _ (List.mem_filter.mp h).1 (by simpa using (List.mem_filter.mp h).2)
    rw [eq,value,Nat.log2_two_pow];exact ok
  have eq : (events xs).map value = live xs := by
    rw [events,List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    intro x mem
    obtain ⟨_,_,e⟩ := cap _ (List.mem_filter.mp mem).1 (by simpa using (List.mem_filter.mp mem).2)
    simp only [Function.comp_apply,e,value,Nat.log2_two_pow];rfl
  exact ((all room).map value).trans (List.Perm.of_eq eq)

end RCompress.Dyadic


namespace RCompress.Dyadic

theorem joined {xs : List Nat} (ok : Chain xs) {x : Nat}
    (before : ∀ y ∈ xs, Allowed x y) (n : Nat) :
    Chain (List.replicate n x ++ xs) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Chain,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro y mem
    rcases List.mem_append.mp mem with hit|rest
    · rw [List.eq_of_mem_replicate hit]
      exact Or.inr (Nat.dvd_refl _)
    · exact before y rest

theorem ordered (bins : List Nat) (n : Nat) : Chain ((lines bins n).map value) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [lines,List.map_append,List.map_replicate]
    apply joined ih
    intro y mem
    obtain ⟨k,hit,rfl⟩ := List.mem_map.mp mem
    exact Or.inr (Nat.pow_dvd_pow _ (Nat.le_of_lt (bounded hit)))

theorem trim (xs : List Nat) : (live xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold live at *
    by_cases eq : x = 0 <;> simp [eq,ih]

theorem empty_moves (xs : List Nat) (room : Nat) :
    left (live xs) room = left xs room := by
  induction xs generalizing room with
  | nil => rfl
  | cons x xs ih =>
    unfold live at *
    by_cases eq : x = 0 <;> simp [eq,left,ih]

end RCompress.Dyadic


namespace RCompress.Dyadic

def spend (budget size howMany : Nat) :=
  budget - min howMany (budget/size) * size

def scan (bins : List Nat) : Nat → Nat → Nat
  | 0,budget => budget
  | d+1,budget => scan bins d (spend budget (value d) (PrefixCode.width bins d))

theorem reduce {x : Nat} (pos : 0 < x) (n k : Nat) (xs : List Nat) :
    left (List.replicate n x++xs) k = left xs (spend k x n) := by
  induction n generalizing k with
  | zero => simp [spend]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,left]
    split
    next fits =>
      rw [ih]
      have qty : 1 ≤ k/x := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
      have base : (k-x)/x = k/x - 1 := by simpa using Nat.sub_mul_div k x 1
      have drop : min (n+1) (k/x) = min n (k/x-1)+1 := by omega
      rw [spend,spend,base,drop,Nat.succ_mul];congr 1;omega
    next too =>
      rw [ih]
      simp [spend,Nat.div_eq_of_lt (Nat.lt_of_not_ge too)]

theorem closed (bins : List Nat) (d k : Nat) :
    scan bins d k = left ((lines bins d).map value) k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [scan,lines,List.map_append,List.map_replicate,
      reduce (show 0 < value d from Nat.two_pow_pos _),ih]

end RCompress.Dyadic


namespace RCompress.Dyadic

def solve (n : Nat) (xs : List Nat) (room : Nat) := scan (buckets n xs) n room

variable {n k : Nat} {xs ys : List Nat}

theorem sufficient (cap : Range n xs) (valid : ys.Sublist xs) (fits : ys.sum ≤ k) :
    solve n xs k ≤ k - ys.sum := by
  have sub : (live ys).Sublist (live xs) := List.Sublist.filter _ valid
  obtain ⟨zs,same,part⟩ := List.exists_perm_sublist sub (recover cap).symm
  have cost : zs.sum = ys.sum := same.sum_nat.trans (trim ys)
  rw [solve,closed,← cost]
  exact minimal part (ordered ..) (by rw [cost];exact fits)

theorem attains (cap : Range n xs) (k : Nat) :
    ∃ us, List.Sublist us xs ∧ us.sum + solve n xs k = k := by
  obtain ⟨sub,le⟩ := selected ((lines (buckets n xs) n).map value) k
  obtain ⟨ys,same,part⟩ := List.exists_perm_sublist sub (recover cap)
  have included : (live xs).Sublist xs := List.filter_sublist
  exact ⟨_,part.trans included,by rw [solve,closed,same.sum_nat,le]⟩

theorem left_eq (cap : Range n xs) (sorted : Chain xs) (k : Nat) :
    solve n xs k = left xs k := by
  obtain ⟨ys,sub,cost⟩ := attains cap k
  have old := (selected xs k).2
  have optimal := minimal sub sorted (show ys.sum ≤ k by omega)
  have fresh := sufficient cap (selected xs k).1 (bounds xs k).2
  omega

end RCompress.Dyadic


namespace RCompress.PrefixCode.Bid

def bestGap (b p : Nat) (xs : List Nat) (room : Nat) :=
  Dyadic.solve b (stakes b p xs) room

variable {b p room : Nat} {xs ys : List Nat}

theorem allowed (depth : 0 < b) (valid : Positive xs) (p : Nat) :
    Dyadic.Range b (stakes b p xs) := by
  intro a mem ne
  obtain ⟨f,hit,rfl⟩ := List.mem_map.mp mem
  have lo := (bounds depth (p+1) f).1
  exact ⟨_,show b-choose b (p+1) f < b by omega,
    amount depth (valid _ hit) (Nat.pos_of_ne_zero ne)⟩

theorem equals (src : Source b xs) (descending : ys.Pairwise (· ≥ ·))
    (perm : xs.Perm ys) (p room : Nat) :
    bestGap b p xs room = (mix b p ys room).gap := by
  have valid : Positive ys := fun _ m => src.weights _ (perm.mem_iff.mpr m)
  have move : (stakes b p xs).Perm (stakes b p ys) := perm.map _
  rw [remains]
  apply Nat.le_antisymm
  · obtain ⟨sub,price⟩ := Dyadic.selected (stakes b p ys) room
    obtain ⟨before,same,ok⟩ := List.exists_perm_sublist sub move.symm
    have bill := same.sum_nat
    have le := Dyadic.sufficient (allowed src.depth src.weights p) ok (show before.sum ≤ room by omega)
    unfold bestGap
    omega
  · obtain ⟨sub,hit,budget⟩ := Dyadic.attains (allowed src.depth src.weights p) room
    obtain ⟨after,same,ok⟩ := List.exists_perm_sublist hit move
    have bill := same.sum_nat
    have le := Dyadic.minimal ok (chain src.depth valid descending p) (show after.sum ≤ room by omega)
    unfold bestGap
    omega

theorem bucket_size (b p : Nat) (xs : List Nat) :
    (Dyadic.buckets b (stakes b p xs)).length = b ∧
      (Dyadic.events (stakes b p xs)).length ≤ xs.length := by
  simp only [Dyadic.buckets,histogram_size,true_and,Dyadic.events,List.length_map]
  apply Nat.le_trans (List.length_filter_le ..)
  simp [stakes]

end RCompress.PrefixCode.Bid
