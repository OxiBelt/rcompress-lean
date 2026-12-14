import RCompress.Cost.MixTally

namespace RCompress.Deflate.Screen
open RCompress.Deflate.Dynamic Describe PrefixCode

variable {p : Prices} {r : Run} {prev : Option Nat} {rs : List Run} {xs : List Nat}

def direct (f : Nat → Bool) : List Run → Nat
  | [] => 0
  | r::rs => (if r.symbol < 16 ∧ f r.symbol then 1 else 0) + direct f rs

theorem direct_count (f : Nat → Bool) (skip : f 0 = false)
    (path : Plan p prev xs rs) :
    xs.countP f ≤ direct f rs + 6*(samples rs).same := by
  induction path with
  | empty => simp [direct]
  | @step v r ys rest first tail ih =>
    have eq : 0 < p r.symbol := first.1
    have cap := first.2.1.1
    have fit := first.2.2
    rw [List.countP_append,List.countP_replicate,direct,samples]
    by_cases low : r.symbol < 16
    · simp only [Run.value,Run.count,low,↓reduceIte,true_and,Mix.plus]
      split <;> omega
    by_cases rep : r.symbol = 16
    · simp [rep,countBits] at fit
      simp only [Run.count,rep,Mix.plus,tally,↓reduceIte]
      simp
      split <;> omega
    · simp only [Run.value,low,rep,↓reduceIte,skip,Bool.false_eq_true,Mix.plus]
      omega

theorem starts (f : Nat → Bool) (skip : f 0 = false)
    (path : Plan p prev xs rs) (old : f (prev.getD 0) = false)
    (live : 0 < xs.countP f) : 0 < direct f rs := by
  induction path with
  | empty => simp at live
  | @step v r ys rest first tail ih =>
    rw [direct]
    split
    next => omega
    next miss =>
      have absent : f (r.value v) = false := by
        unfold Run.value
        by_cases low : r.symbol < 16
        · rw [ite_eq_left low];exact Bool.eq_false_iff.mpr (fun h => miss ⟨low,h⟩)
        rw [ite_eq_right low];split <;> assumption
      rw [List.countP_append,List.countP_replicate,absent] at live
      simp only [Option.getD_some] at ih
      simpa using ih absent (by simpa using live)

def unit (i : Nat) := decide (i = 1)
def deeper (i : Nat) := decide (1 < i)

theorem labels (rs : List Run) :
    direct unit rs = (samples rs).ones ∧ direct deeper rs ≤ (samples rs).other := by
  induction rs with
  | nil => simp [direct,samples]
  | cons r rs ih =>
    simp only [direct,samples,Mix.plus,unit,deeper,decide_eq_true_eq,tally]
    rcases Nat.lt_or_ge r.symbol 16 with small|big
    · by_cases one : r.symbol = 1
      · simp [one,ih]
      simp [one,small];split <;> omega
    · have notOne : r.symbol ≠ 1 := by omega
      simp only [notOne,Nat.not_lt.mpr big,false_and,↓reduceIte]
      split <;> first | (dsimp only;omega) | (split <;> dsimp only <;> omega)

def Rich (s : Mix) :=
  0 < s.ones ∧ 0 < s.other ∧ (s.same = 0 → 2 ≤ s.ones ∧ 2 ≤ s.other)

theorem rich (path : Plan p none xs rs) (ones : 2 ≤ xs.countP unit)
    (other : 2 ≤ xs.countP deeper) : Rich (samples rs) := by
  have lo := starts unit rfl path rfl (by omega)
  have hi := starts deeper rfl path rfl (by omega)
  have lc := direct_count unit rfl path
  have hc := direct_count deeper rfl path
  have := labels rs
  unfold Rich;omega

end RCompress.Deflate.Screen
