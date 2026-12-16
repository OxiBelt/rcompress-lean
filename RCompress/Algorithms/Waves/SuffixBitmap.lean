import RCompress.Algorithms.Waves.RelativeIndex

namespace RCompress.LZ.Wave.Local

/-- Ages are one-based. Position zero in the bitmap is the newest row. -/
structure Marked (α : Type) where
  rows : Recent (List α)
  marks : Nat

namespace Marked
variable {α : Type}

def init (slots : Nat) : Marked α := ⟨Recent.init slots [],0⟩

def bit (v : List α) := (!v.isEmpty).toNat

def push (q : Marked α) (v : List α) : Marked α :=
  ⟨q.rows.push v,(2*q.marks+bit v)%2^q.rows.slots.size⟩

def live (q : Marked α) (age : Nat) := q.marks.testBit (age-1)

structure Valid (q : Marked α) (n : Nat) : Prop where
  size : q.rows.slots.size = n
  cursor : q.rows.cursor < max 1 n
  bound : q.marks < 2^n
  exact : ∀ d, 0 < d → d ≤ n → q.live d = !(q.rows.read [] d).isEmpty

theorem start (n : Nat) : (init (α := α) n).Valid n := by
  refine ⟨Array.size_replicate,?_,Nat.two_pow_pos _,?_⟩
  · change 0 < max 1 n;omega
  intro d _ _
  simp only [live,init,Recent.init,Recent.read,Array.size_replicate,
    Array.getElem?_replicate,Nat.zero_testBit]
  split <;> rfl

theorem newest (q : Marked α) (v : List α) (room : 0 < q.rows.slots.size) :
    (q.push v).live 1 = !v.isEmpty := by
  rw [live,push,show 1-1 = 0 by decide,Nat.testBit_mod_two_pow,decide_eq_true room,
    Bool.true_and,Nat.testBit_zero,bit]
  cases v.isEmpty <;> simp <;> omega

theorem prior (q : Marked α) (v : List α) {d : Nat} (pos : 0 < d)
    (room : d < q.rows.slots.size) : (q.push v).live (d+1) = q.live d := by
  have small : bit v < 2 := by simp [bit];cases v.isEmpty <;> decide
  rw [live,live,push,Nat.add_sub_cancel,Nat.testBit_mod_two_pow,decide_eq_true room,
    Bool.true_and,show d = (d-1)+1 from (by omega),Nat.testBit_add_one]
  rw [show (2*q.marks+bit v)/2 = q.marks by omega,Nat.add_sub_cancel]

theorem next {q : Marked α} {n : Nat} (h : q.Valid n) (v : List α) : (q.push v).Valid n := by
  have cur := h.cursor
  refine ⟨by simp [push,Recent.push,h.size],?_,?_,?_⟩
  · simp only [push,Recent.push,h.size,Ring.next];split <;> omega
  · simp only [push,h.size];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  intro d pos le
  have head : q.rows.cursor < n := by omega
  cases d with
  | zero => omega
  | succ d =>
    by_cases fresh : d = 0
    · subst d
      rw [newest q v (by rw [h.size];omega)]
      simp only [push,Recent.read,Recent.push,Array.size_setIfInBounds,h.size,Ring.newest head,
        Array.getElem?_setIfInBounds_self,ite_eq_left head]
      rfl
    · obtain ⟨eq,other⟩ := Ring.older head (show 0 < d by omega) (by omega : d < n)
      rw [prior q v (by omega) (by rw [h.size];omega),h.exact d (by omega) (by omega)]
      simp only [push,Recent.read,Recent.push,Array.size_setIfInBounds,h.size,eq,
        Array.getElem?_setIfInBounds_ne other]

end Marked
end RCompress.LZ.Wave.Local
