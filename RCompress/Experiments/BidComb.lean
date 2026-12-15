import RCompress.Cost.GapDecision

namespace RCompress.PrefixCode.Bid.Comb
open Dual

def quarter (b : Nat) := slots b 2
def head (b : Nat) := 2*quarter b-1
def cut (b : Nat) := 4*head b

def run (b : Nat) := List.range' 2 (b-2)
def rest (b : Nat) := run b ++ [b-1]
def exampleWeights (b : Nat) := 1 :: head b :: (rest b).map (slots b)
def cheap (b : Nat) := b :: 1 :: (run b ++ [b])
def over (b : Nat) := b :: 1 :: rest b
def under (b : Nat) := b :: 2 :: rest b
def output (b : Nat) := 2 :: 2 :: rest b

variable {b : Nat}

theorem units (high : 3 ≤ b) :
    2 ≤ quarter b ∧ 2^b = 4*quarter b ∧ slots b 1 = 2*quarter b ∧
    2^b ≤ cut b-1 ∧ cut b < 2*2^b := by
  have m : 2 ≤ quarter b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b-2 by omega)
  have x : slots b 1 = quarter b * 2 := twice (by omega : 1 < b)
  have y : slots b 0 = slots b 1 * 2 := twice (by omega : 0 < b)
  rw [slots,Nat.sub_zero] at y
  unfold cut head;omega

theorem range (high : 3 ≤ b) : ∀ d ∈ rest b, 2 ≤ d ∧ d < b := by
  simp only [rest,run,List.mem_append,List.mem_range'_1,List.mem_singleton]
  intro d mem;omega

theorem enough (high : 3 ≤ b) :
    2 ≤ (exampleWeights b).length ∧ (exampleWeights b).length ≤ 2^b := by
  have power : b+1 ≤ 2^b := by
    clear high
    induction b with
    | zero => exact Nat.le_refl _
    | succ b ih => rw [Nat.pow_succ];omega
  simp only [exampleWeights,List.length_cons,List.length_map,rest,run,List.length_append,
    List.length_nil,List.length_range']
  omega

theorem ready (high : 3 ≤ b) : Source b (exampleWeights b) := by
  refine ⟨by omega,?_,(enough high).1,(enough high).2⟩
  have := (units high).1
  intro v mem
  rcases List.mem_cons.mp mem with rfl|tail
  · decide
  rcases List.mem_cons.mp tail with rfl|other
  · unfold head;omega
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp other
  exact Nat.two_pow_pos _

theorem largest (high : 3 ≤ b) : peak (exampleWeights b) = head b := by
  obtain ⟨_,mem,all⟩ := highest (ready high)
  apply Nat.le_antisymm _ (all _ (by simp [exampleWeights]))
  have positive := (units high).1
  rcases List.mem_cons.mp mem with eq|tail
  · rw [eq,head];omega
  rcases List.mem_cons.mp tail with eq|other
  · rw [eq];exact Nat.le_refl _
  obtain ⟨d,live,eq⟩ := List.mem_map.mp other
  have le : slots b d ≤ quarter b := Dual.mono b (range high _ live).1
  rw [← eq,head];omega

end RCompress.PrefixCode.Bid.Comb
