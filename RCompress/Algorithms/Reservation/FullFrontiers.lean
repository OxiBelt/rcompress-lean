import RCompress.Algorithms.Reservation.LinearPrices

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def weight (write excess : Nat) (q : Point) :=
  write*q.writes + excess*q.excess

def Supported (v : Nat) (q : Point) :=
  ∃ a b, 0 < a+b ∧ ∀ z ∈ profile v, weight a b q ≤ weight a b z

theorem witness : profile 119 =
    [⟨59,229,118⟩,⟨60,230,117⟩,⟨62,233,113⟩] := by decide +kernel

theorem interior : (⟨60,230,117⟩ : Point) ∈ profile 119 ∧
    ¬Supported 119 ⟨60,230,117⟩ := by
  constructor
  · rw [witness];simp
  · rintro ⟨a,b,pos,choose⟩
    rw [witness] at choose
    simp only [List.forall_mem_cons,weight] at choose
    omega

def window := 2^24-16
def low : Point := ⟨8388599,33554357,16777199⟩
def first : Point := ⟨8388600,33554358,16777198⟩
def second : Point := ⟨8388602,33554361,16777197⟩
def high : Point := ⟨8388606,33554368,16777177⟩

theorem four : profile window = [low,first,second,high] := by decide +kernel

theorem invisible {q : Point} (middle : q = first ∨ q = second) :
    (∃ xs, Efficient (fixed 2 3 4) window xs ∧ observe (fixed 2 3 4) window xs = q) ∧
    ¬Supported window q := by
  constructor
  · apply sound.mp
    rw [four]
    rcases middle with rfl|rfl <;> simp
  · rintro ⟨a,b,pos,choose⟩
    rw [four] at choose
    rcases middle with rfl|rfl <;>
      simp only [List.forall_mem_cons,weight,low,first,second,high] at choose <;>
      omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
