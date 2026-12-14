import RCompress.Formats.Zstd.GridCeiling
import RCompress.Core.Numbering

namespace RCompress.Zstd.Grid

/-- Restrict the alternative model to binary tests of the demand
    and constant leaf answers. A test may use an arbitrary predicate. -/
inductive Tree where
  | ret (v : Option UInt8)
  | test (f : Nat → Bool) (yes no : Tree)

namespace Tree

def run : Tree → Nat → Option UInt8
  | .ret v,_ => v
  | .test f l r,n => if f n then l.run n else r.run n

def height : Tree → Nat
  | .ret _ => 0
  | .test _ l r => max l.height r.height + 1

def path : Tree → Nat → Nat
  | .ret _,_ => 0
  | .test f l r,n => if f n then 2*l.path n + 1 else 2*r.path n

theorem small (t : Tree) (n : Nat) : t.path n < 2^t.height := by
  induction t with
  | ret => exact Nat.zero_lt_succ _
  | test f l r left right =>
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.height r.height)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.height r.height)
    rw [height,Nat.pow_succ,path]
    split <;> omega

theorem same {a b : Nat} (t : Tree) (eq : t.path a = t.path b) : t.run a = t.run b := by
  induction t with
  | ret => rfl
  | test f l r left right =>
    simp only [path,run] at *
    cases p : f a <;> cases q : f b <;>
      simp only [p,q,Bool.false_eq_true,↓reduceIte] at eq ⊢
    · exact right (by omega)
    · omega
    · omega
    · exact left (by omega)

def half (cap lo : Nat) : Nat → Tree
  | 0 => .ret (if windowSize lo ≤ cap then some lo.toUInt8 else none)
  | h+1 =>
    let boundary := lo+2^h
    .test (fun n => decide (n ≤ windowSize (boundary-1))) (half cap lo h) (half cap boundary h)

def balanced (cap : Nat) :=
  test (fun n => decide (n ≤ windowSize 255)) (half cap 0 8) (.ret none)

theorem half_eq (cap lo h n : Nat) (low : lo ≤ ceiling n) (hi : ceiling n < lo+2^h) :
    (half cap lo h).run n =
      if windowSize (ceiling n) ≤ cap then some (ceiling n).toUInt8 else none := by
  induction h generalizing lo with
  | zero =>
    rw [Nat.pow_zero] at hi
    rw [half,run,show ceiling n = lo by omega]
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    simp only [half,run,decide_eq_true_eq,← adjoint]
    have := Nat.two_pow_pos h
    split <;> exact ih _ (by omega) (by omega)

theorem balanced_eq (cap n : Nat) : (balanced cap).run n = choose n cap := by
  simp only [balanced,run,decide_eq_true_eq,← adjoint,choose,Bool.and_eq_true]
  split
  next le =>
    rw [half_eq _ _ _ _ (by omega) (by omega)]
    simp [show ceiling n < 256 by omega]
  next => simp [show ¬ceiling n < 256 by omega]

theorem balanced_height (cap : Nat) : (balanced cap).height = 9 := by
  have depth (h lo : Nat) : (half cap lo h).height = h := by
    induction h generalizing lo <;> simp [half,height, *]
  simp [balanced,height,depth]

theorem distinct (i j : Fin 257)
    (eq : choose (windowSize i.val) (windowSize 255) =
      choose (windowSize j.val) (windowSize 255)) : i = j := by
  simp only [choose,retract,Bool.and_eq_true,decide_eq_true_eq,order] at eq
  apply Fin.ext
  split at eq <;> split at eq
  · have e := congrArg UInt8.toNat (Option.some.inj eq)
    simp only [UInt8.toNat_ofNat'] at e
    omega
  · contradiction
  · contradiction
  · omega

theorem minimum (t : Tree) (correct : ∀ n, t.run n = choose n (windowSize 255)) :
    9 ≤ t.height := by
  have injective (i j : Fin 257) (e : t.path (windowSize i.val) = t.path (windowSize j.val)) :
      i = j := distinct _ _ (by rw [← correct,← correct]; exact t.same e)
  have le : 257 ≤ 2^t.height :=
    (Numbering.numbers 257 (by decide)).minimum _ injective _ (fun _ => t.small _)
  by_cases h : t.height ≤ 8
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · omega

end Tree
end RCompress.Zstd.Grid
