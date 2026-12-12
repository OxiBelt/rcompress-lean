import RCompress.Formats.Brotli.Singleton

/-! Invert a two-symbol simple code by one numerical comparison.
    No encoder-side alphabet-width table is needed. -/
namespace RCompress.Brotli.Binary
open Wire PrefixCode

def weight (a b s : Nat) := if s = a ∨ s = b then 1 else 0

def widths (limit a b : Nat) := (List.range limit).map (weight a b)

theorem pair_eq (limit a b : Nat) :
    assignSimple limit [a,b] false = widths limit a b := by
  unfold assignSimple widths
  apply List.map_congr_left
  intro s _
  by_cases x : s = a
  · subst s;simp [weight,simpleLengths]
  by_cases y : s = b
  · subst s;simp [weight,simpleLengths,List.idxOf_cons,Ne.symm x]
  simp [weight,simpleLengths,List.idxOf_cons,x,y,Ne.symm x,Ne.symm y]

variable {limit a b : Nat}

theorem ones (ne : a ≠ b) (xs : List Nat) :
    (xs.map (weight a b)).count 1 = xs.count a + xs.count b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,ih,weight,beq_iff_eq]
    by_cases ha : x = a
    · subst x;simp [ne];omega
    by_cases hb : x = b
    · subst x;simp [Ne.symm ne,Nat.add_assoc]
    simp [ha,hb]

theorem atMost (w : Nat) (h : w ∈ widths limit a b) : w ≤ 1 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  unfold weight;split <;> decide

theorem full (ne : a ≠ b) (x : a < limit) (y : b < limit) : used (widths limit a b) 3 = 8 := by
  have few (n : Nat) (h : 1 < n) : (widths limit a b).count n = 0 :=
    List.count_eq_zero_of_not_mem (fun m => Nat.not_le_of_lt h (atMost _ m))
  have count : (widths limit a b).count 1 = 2 := by
    rw [widths,ones ne,List.count_range,List.count_range,ite_eq_left x,ite_eq_left y]
  simp only [used,few 2 (by decide),few 3 (by decide),count]

theorem fits (ne : a ≠ b) (x : a < limit) (y : b < limit) : Fits (widths limit a b) 3 :=
  ⟨Nat.le_of_eq (full ne x y), fun n h => Nat.le_trans (atMost _ h) (by decide)⟩

def book (ne : a ≠ b) (x : a < limit) (y : b < limit) :=
  Code.regular (fastBook .shorterFirst (widths limit a b) (fits ne x y))

def header (limit a b : Nat) := low 2 1 ++ simpleBits limit [a,b] false

theorem read (ne : a ≠ b) (x : a < limit) (y : b < limit) (tail : Bits) :
    (prefixCode limit).run (header limit a b ++ tail) = some (book ne x y,tail) := by
  have ok : simpleBook limit [a,b] false = some (book ne x y) := by
    simp only [simpleBook,show [a,b].Nodup ∧ [a,b].all (· < limit) by simp [ne,x,y],
      ↓reduceIte,pair_eq,complete,fits ne x y,full ne x y,show 8 = 2^3 by rfl]
    rfl
  exact read_simple (by simp) (fun _ => rfl) (by simp [x,y]) ok _

theorem header_size (limit a b : Nat) : (header limit a b).length = 4 + 2*alphabetBits limit := by
  simp [header,simpleBits,putFields_len]
  omega

theorem rank {s : Nat} (ne : a ≠ b) (lt : s < limit) (mem : s = a ∨ s = b) :
    width (widths limit a b) s = 1 ∧
    numeral .shorterFirst (widths limit a b) s 1 =
      (if a < s then 1 else 0) + (if b < s then 1 else 0) := by
  constructor
  · simp [width,widths,List.getElem?_range lt,weight,mem]
  · simp only [numeral,base,used,Nat.mul_zero,Nat.zero_add,Nat.sub_self]
    rw [widths,← List.map_take,List.take_range,Nat.min_eq_left (Nat.le_of_lt lt),ones ne,
      List.count_range,List.count_range]

theorem first (ne : a ≠ b) (x : a < limit) (y : b < limit) (r : Bits) :
    (book ne x y).symbol.run (decide (b < a) :: r) = some (a,r) := by
  obtain ⟨w,id⟩ := rank ne x (.inl rfl)
  rw [Code.exact]
  change 0 < width (widths limit a b) a ∧ _ = word .shorterFirst _ a ++ r
  rw [word]
  simp only [w,id, Nat.lt_irrefl,↓reduceIte,Nat.zero_add]
  split <;> simp_all [high,low]

theorem second (ne : a ≠ b) (x : a < limit) (y : b < limit) (r : Bits) :
    (book ne x y).symbol.run (decide (a < b) :: r) = some (b,r) := by
  obtain ⟨w,id⟩ := rank ne y (.inr rfl)
  rw [Code.exact]
  change 0 < width (widths limit a b) b ∧ _ = word .shorterFirst _ b ++ r
  rw [word]
  simp only [w,id,Nat.lt_irrefl,↓reduceIte,Nat.add_zero]
  split <;> simp_all [high,low]

end RCompress.Brotli.Binary
