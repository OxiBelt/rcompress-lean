import RCompress.Formats.Zlib.Preset.AmbiguousStream

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- Distinct positive demands of complete FDICT queries, plus zero history. -/
def levels := [0,16,256,512,1024,2048,4096,8192,16384,32768]

def rank (ls : List Nat) (x : Nat) := ls.countP (fun r => decide (r ≤ x))

theorem mono (ls : List Nat) {a b : Nat} (le : a ≤ b) : rank ls a ≤ rank ls b := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [rank,List.countP_cons,decide_eq_true_eq] at *
    split <;> split <;> omega

theorem jumps {ls : List Nat} {a b : Nat} (lt : a < b) (mem : b ∈ ls) :
    rank ls a < rank ls b := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · have le := mono xs (Nat.le_of_lt lt)
      simp only [rank,List.countP_cons,decide_eq_true_eq] at *
      split <;> split <;> omega
    · have smaller := ih later
      simp only [rank,List.countP_cons,decide_eq_true_eq] at *
      split <;> split <;> omega

theorem reflects {ls : List Nat} {a b : Nat} (mem : b ∈ ls) :
    rank ls b ≤ rank ls a ↔ b ≤ a := by
  exact ⟨fun le => Nat.le_of_not_gt fun lt => Nat.not_le.mpr (jumps lt mem) le,mono ls⟩

def tier (x : Nat) := rank levels x

theorem bounds (x : Nat) : 1 ≤ tier x ∧ tier x ≤ 10 := by
  have lo := mono levels (Nat.zero_le x)
  have one : rank levels 0 = 1 := by decide
  rw [one] at lo
  exact ⟨lo,Nat.le_trans List.countP_le_length (Nat.le_refl 10)⟩

end Signature

end RCompress.Zlib.Preset
