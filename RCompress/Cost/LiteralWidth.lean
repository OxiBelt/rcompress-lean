import RCompress.Cost.UniformOptimum
import RCompress.Formats.Brotli.InsertBlock

namespace RCompress.Brotli.Write.Flat
open Run.FlatCost

def eligible (ws : List Nat) (d : Nat) := 0 < d ∧ d ≤ 8 ∧ ∀ s ∈ ws, s < 2^d

def need (ws : List Nat) := ((ws.max?).getD 0).log2 + 1
def bits (d n : Nat) := size 256 d + d*n

def depth (ws : List Nat) :=
  let d := need ws
  if d = 7 ∧ ws.length < 4 then 8 else d

variable {ws : List Nat} {d n j : Nat}

theorem lower (ws : List Nat) (pos : 0 < d) : need ws ≤ d ↔ ∀ s ∈ ws, s < 2^d := by
  rw [need]
  cases hit : ws.max? with
  | none =>
    have eq := List.max?_eq_none_iff.mp hit
    subst ws
    simp [show Nat.log2 0 = 0 by decide];omega
  | some v =>
    obtain ⟨value,high⟩ := List.max?_eq_some_iff.mp hit
    simp only [Option.getD_some]
    constructor
    · intro le s mem
      exact Nat.lt_of_le_of_lt (high s mem) (Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide : 0 < 2) le))
    · intro all
      by_cases zero : v = 0
      · rw [zero,show Nat.log2 0 = 0 by decide];exact pos
      · exact (Nat.log2_lt zero).mpr (all v value)

theorem valid (source : ∀ i ∈ ws, i < 256) : eligible ws (depth ws) := by
  have hi : need ws ≤ 8 := (lower ws (by decide)).mpr source
  have pos : 0 < need ws := Nat.zero_lt_succ _
  rw [depth]
  split
  · exact ⟨by decide,Nat.le_refl _,source⟩
  · exact ⟨pos,hi,(lower ws pos).mp (Nat.le_refl _)⟩

theorem starts (lo : 1 ≤ d) (small : d ≤ 6) (enough : d ≤ j) (cap : j ≤ 8) :
    size 256 d ≤ size 256 j := by
  have all : ∀ a : Fin 7, ∀ b : Fin 9, 1 ≤ a.val → a.val ≤ b.val →
      size 256 a.val ≤ size 256 b.val := by decide +kernel
  exact all ⟨d,Nat.lt_succ_of_le small⟩ ⟨j,Nat.lt_succ_of_le cap⟩ lo enough

theorem best_width (competitor : eligible ws j) :
    bits (depth ws) ws.length ≤ bits j ws.length := by
  obtain ⟨pos,high,covered⟩ := competitor
  have enough := (lower ws pos).mpr covered
  have lo : 1 ≤ need ws := Nat.zero_lt_succ _
  by_cases cheap : need ws ≤ 6
  · rw [depth,ite_eq_right (by omega)]
    exact Nat.add_le_add (starts lo cheap enough high) (Nat.mul_le_mul_right _ enough)
  by_cases last : need ws = 8
  · rw [depth,ite_eq_right (by omega),show j = need ws by omega]
    exact Nat.le_refl _
  have seven : need ws = 7 := by omega
  rcases (show j = 7 ∨ j = 8 by omega) with rfl|rfl <;>
    simp only [depth,seven,true_and,bits] <;> split <;>
    simp only [show size 256 7 = 32 by decide +kernel,show size 256 8 = 28 by decide +kernel] <;> omega

theorem gap (n : Nat) : bits 8 n < bits 7 n ↔ n < 4 := by
  rw [bits,bits,show size 256 7 = 32 by decide +kernel,show size 256 8 = 28 by decide +kernel]
  omega

theorem byte_bound (xs : Bytes) : ∀ i ∈ symbols xs, i < 256 := by
  intro i mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact b.toNat_lt

end RCompress.Brotli.Write.Flat
