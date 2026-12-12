import RCompress.Prefix.Counters

namespace RCompress.Zstd.Huffman
open PrefixCode

def weightMass (w : Nat) := if w = 0 then 0 else 2^(w-1)
def total (ws : List Nat) := (ws.map weightMass).sum
def asWidth (depth w : Nat) := if w = 0 then 0 else depth + 1 - w

/-- The omitted final weight makes the capacity exactly a power of two.
    A depth is witnessed by a weight-one symbol. -/
def Complete (explicit widths : List Nat) (depth : Nat) : Prop :=
  0 < depth ∧ depth ≤ 11 ∧ explicit.length ≤ 255 ∧
  2^(depth-1) ≤ total explicit ∧ total explicit < 2^depth ∧
  ∃ last, 0 < last ∧ total explicit + 2^(last-1) = 2^depth ∧
    (∀ w ∈ explicit ++ [last], w ≤ depth) ∧ 1 ∈ explicit ++ [last] ∧
    widths = (explicit ++ [last]).map (asWidth depth)

def finish (ws : List Nat) : Option (List Nat × Nat) := do
  if ws.length ≤ 255 ∧ ws.all (· ≤ 11) then
    let s := total ws
    let d := s.log2+1
    let gap := 2^d-s
    let last := gap.log2+1
    let complete := ws ++ [last]
    if 0 < s ∧ d ≤ 11 ∧ 2^gap.log2 = gap ∧ complete.all (· ≤ d) ∧ 1 ∈ complete then
      some (complete.map (asWidth d), d)
    else none
  else none

variable {ws widths : List Nat} {depth : Nat}

theorem finish_iff : finish ws = some (widths,depth) ↔ Complete ws widths depth := by
  constructor
  · intro e
    unfold finish at e
    split at e
    next guard =>
      dsimp only at e
      split at e
      next ok =>
        obtain ⟨pos,maxDepth,power,bounded,one⟩ := ok
        cases e
        have hi := Nat.lt_log2_self (n := total ws)
        refine ⟨by omega,maxDepth,guard.1,?_,hi,_,Nat.zero_lt_succ _,?_,?_,one,rfl⟩
        · simpa using Nat.log2_self_le (Nat.ne_of_gt pos)
        · rw [Nat.succ_sub_one,power]
          omega
        · simpa only [List.all_eq_true,decide_eq_true_eq] using bounded
      next => contradiction
    next => contradiction
  · rintro ⟨pos,cap,len,lo,hi,last,positive,eq,limited,one,rfl⟩
    have hp := Nat.two_pow_pos (depth-1)
    have hs : total ws ≠ 0 := by omega
    have d : (total ws).log2+1 = depth := by
      have := (Nat.le_log2 hs).mpr lo
      have := (Nat.log2_lt hs).mpr hi
      omega
    have gap : 2^depth - total ws = 2^(last-1) := by omega
    have input : ws.all (· ≤ 11) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact decide_eq_true (Nat.le_trans (limited x (by simp [hx])) cap)
    have bound : (ws ++ [last]).all (· ≤ depth) = true := by simpa only [List.all_eq_true,decide_eq_true_eq] using limited
    simp only [finish,len,input,true_and,↓reduceIte,d,gap,Nat.log2_two_pow,
      Nat.sub_add_cancel positive,show 0 < total ws by omega,cap,bound,one]

theorem used_append (xs ys : List Nat) (n : Nat) :
    used (xs ++ ys) n = used xs n + used ys n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [used,ih,List.count_append]
    omega

theorem single_capacity (w n : Nat) :
    used [w] n = if 0 < w ∧ w ≤ n then 2^(n-w) else 0 := by
  induction n with
  | zero => simp [used]; omega
  | succ n ih =>
    rw [used,ih]
    by_cases eq : w = n+1
    · simp [eq,show ¬ n+1 ≤ n by omega]
    by_cases active : 0 < w ∧ w ≤ n
    · have next : 0 < w ∧ w ≤ n+1 := by omega
      rw [ite_eq_left active,ite_eq_left next,show n+1-w = n-w+1 by omega,Nat.pow_succ 2 (n-w)]
      simp [eq,Nat.mul_comm]
    · have no : ¬(0 < w ∧ w ≤ n+1) := by omega
      simp [active,no,eq]

theorem mass_capacity (d : Nat) (ws : List Nat) (bound : ∀ w ∈ ws, w ≤ d) :
    used (ws.map (asWidth d)) d = total ws := by
  induction ws with
  | nil =>
    change used [] d = 0
    clear bound
    induction d <;> simp [used, *]
  | cons w ws ih =>
    have le := bound w (List.mem_cons_self ..)
    have rest := ih fun x hx => bound x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons,← List.singleton_append,used_append,single_capacity,rest]
    simp only [total,List.map_cons,List.sum_cons]
    by_cases e : w = 0
    · simp [e,asWidth,weightMass]
    · have v : 0 < d+1-w ∧ d+1-w ≤ d := by omega
      simp only [weightMass,asWidth,e,↓reduceIte,v,true_and,show d-(d+1-w) = w-1 by omega]

theorem Complete.capacity (ok : Complete ws widths depth) :
    Fits widths depth ∧ used widths depth = 2^depth ∧ widths.length ≤ 256 := by
  obtain ⟨_,_,len,_,_,last,pos,eq,limited,_,rfl⟩ := ok
  have size := mass_capacity depth _ limited
  have sum : total (ws ++ [last]) = 2^depth := by
    simpa [total,weightMass,Nat.ne_of_gt pos] using eq
  rw [sum] at size
  refine ⟨⟨Nat.le_of_eq size,?_⟩,size,by simp; omega⟩
  intro w mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  unfold asWidth
  split <;> omega

end RCompress.Zstd.Huffman
