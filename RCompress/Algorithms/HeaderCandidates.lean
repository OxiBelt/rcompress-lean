import RCompress.Spec.HeaderSplit

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic

def bucket (symbol base count n : Nat) :=
  (List.range (min count (n+1-base))).map (Run.mk symbol)

def gate (test : Prop) [Decidable test] (rs : Unit → List Run) := if test then rs () else []

def options (prev : Option Nat) (w n : Nat) :=
  gate (w < 16 ∧ 0 < n) (fun _ => [⟨w,0⟩]) ++
    gate (prev = some w) (fun _ => bucket 16 3 4 n) ++
    gate (w = 0) (fun _ => bucket 17 3 8 n ++ bucket 18 11 128 n)

def available (p : Prices) (prev : Option Nat) (w n : Nat) :=
  (options prev w n).filter fun r => 0 < p r.symbol

variable {w n : Nat} {prev : Option Nat} {r : Run} {p : Prices}

theorem bucket_iff {s base count : Nat} :
    r ∈ bucket s base count n ↔ r.symbol = s ∧ r.extra < count ∧ r.extra+base ≤ n := by
  obtain ⟨a,x⟩ := r
  simp only [bucket,List.mem_map,List.mem_range,Run.mk.injEq]
  constructor
  · rintro ⟨y,lt,rfl,rfl⟩;omega
  · rintro ⟨rfl,lo,hi⟩;exact ⟨_,by omega,rfl,rfl⟩

theorem gate_iff {test : Prop} [Decidable test] {rs : Unit → List Run} :
    r ∈ gate test rs ↔ test ∧ r ∈ rs () := by unfold gate;split <;> simp_all

theorem options_iff :
    r ∈ options prev w n ↔ r.enabled prev ∧ r.extra < 2^countBits r.symbol ∧
      r.value prev = w ∧ r.count ≤ n := by
  obtain ⟨s,k⟩ := r
  simp only [options,List.mem_append,gate_iff,bucket_iff,List.mem_singleton,Run.mk.injEq,
    Run.enabled,Run.value,Run.count,countBits]
  cases prev <;> simp only [Option.getD_none,Option.getD_some] <;> grind

theorem available_iff :
    r ∈ available p prev w n ↔ Allowed p prev r ∧ r.value prev = w ∧ r.count ≤ n := by
  simp only [available,List.mem_filter,options_iff,decide_eq_true_eq,Allowed]
  grind

theorem prefix_exact {tail : List Nat} :
    r ∈ available p prev w (span w (w::tail)) ↔
    Allowed p prev r ∧ ∃ ys, w::tail = List.replicate r.count (r.value prev) ++ ys := by
  rw [available_iff]
  constructor
  · rintro ⟨ok,eq,le⟩;exact ⟨ok,eq.symm ▸ span_iff.mp le⟩
  · rintro ⟨ok,ys,eq⟩
    have same := congrArg List.head? eq
    rw [show r.count = r.count-1+1 by have := r.positive;omega,List.replicate_succ] at same
    have word : r.value prev = w := by simpa using same.symm
    rw [word] at eq
    exact ⟨ok,word,span_iff.mpr ⟨ys,eq⟩⟩

theorem window_size (s base count n : Nat) :
    (bucket s base count n).length = min count (n+1-base) := by simp [bucket]

theorem trial_limit (p : Prices) (prev : Option Nat) (w n : Nat) :
    (available p prev w n).length ≤
      if n < 3 then 1 else if w ≠ 0 then 5 else 141 := by
  refine Nat.le_trans (List.length_filter_le ..) ?_
  simp only [options,List.length_append,gate]
  repeat' first | omega | (split <;> simp only [List.length_nil,List.length_cons,List.length_append,window_size])
  all_goals repeat' first | omega | split

end RCompress.Deflate.Describe
