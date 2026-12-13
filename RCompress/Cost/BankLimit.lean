import RCompress.Cost.FullFloor

namespace RCompress.Zstd.Huffman.Dyadic
open PrefixCode

variable {ls : List Nat}

/-- Supporting lines for the integral powers of two at widths 2, 3 and 4. -/
theorem localK {k : Nat} (range : 0 < k ∧ k ≤ 5) :
    10 ≤ 2^(5-k)+2*k ∧ 16 ≤ 2^(5-k)+4*k := by
  have := show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem sumK (live : ∀ k ∈ ls, 0 < k ∧ k ≤ 5) :
    10*ls.length ≤ PM.area 5 ls + 2*ls.sum ∧
    (0 < ls.length → 10*ls.length + 6 ≤ PM.area 5 ls + 2*(ls.sum + width ls 0)) := by
  induction ls with
  | nil => simp [PM.area]
  | cons k ks ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp live
    have head := localK one
    have sum := (ih tail).1
    rw [PM.area_cons,List.length_cons,List.sum_cons,show width (k::ks) 0 = k from rfl]
    omega

def rounds : Nat → List Nat
  | 0 => []
  | n+1 => List.range 12 ++ rounds n

def challenge := rounds 21 ++ [0,0,0]

theorem roundCost (ok : Full ls) (n : Nat) : bill ls (rounds n) = n*ls.sum := by
  have all : (List.range 12).map (width ls) = ls := by
    apply List.ext_getElem
    · simp [ok.size]
    · intro i h g
      simp [width,List.getElem?_eq_getElem g]
  induction n with
  | zero => simp [rounds,bill]
  | succ n ih =>
    rw [Nat.succ_mul,← ih]
    simp only [rounds,bill,List.map_append,all,List.sum_append,Nat.add_comm]

theorem witness : challenge.length = 255 ∧ ∀ i ∈ challenge, i < 12 := by
  refine ⟨by decide +kernel,?_⟩
  have mem (n : Nat) : ∀ i ∈ rounds n, i < 12 := by
    induction n with
    | zero => simp [rounds]
    | succ n ih => simp [rounds];exact fun i h => h.elim id (ih i)
  simp [challenge];intro i h;exact h.elim (mem 21 i) (by omega)

theorem challengeCost (ok : Full ls) : cost ls challenge = 21*ls.sum + width ls 0 := by
  have clip (ys : List Nat) : charged (ys ++ [0,0,0]) = ys ++ [0] := by
    rw [show ys ++ [0,0,0] = (ys ++ [0]) ++ [0,0] by simp]
    unfold charged
    rw [List.length_append,show [0,0].length = 2 from rfl,Nat.add_sub_cancel,List.take_left]
  rw [cost,challenge,clip,← roundCost ok]
  simp [bill]

/-- A lower bound for any full price tree, even one chosen after seeing the input.
    The weight string here is unconstrained by the Kraft equation of the outer book. -/
theorem minimax (ok : Full ls) : 927 ≤ cost ls challenge ∧ 124 ≤ size ls challenge := by
  rw [size,challengeCost ok]
  have bound := sumK ok.active
  rw [ok.size,← PM.occupancy ok.active,ok.filled] at bound
  have := minimumHeader ok
  omega

theorem sharp : cost (train challenge) challenge = 927 ∧ size (bank challenge) challenge = 124 :=
  ⟨Nat.le_antisymm (upper witness.2 (Nat.le_of_eq witness.1)) (minimax (train_ok _)).1,
    Nat.le_antisymm (bank_size witness.2 (Nat.le_of_eq witness.1)) (minimax (bank_ok _)).2⟩

end RCompress.Zstd.Huffman.Dyadic
