import RCompress.Formats.Zstd.Huffman.FieldWitness
import RCompress.Core.Numbering

namespace RCompress.Zstd.Huffman.Fields
open Wire

def offset (k : Nat) :=
  if k ≤ 8 then 2^k-1 else if k = 9 then 511 else if k = 10 then 765 else 1017

def rank (r : Reservoir) := offset r.size + r.data

def expand (i : Nat) : Reservoir :=
  let k := if i < 511 then (i+1).log2 else if i < 765 then 9 else if i < 1017 then 10 else 11
  ⟨i-offset k,k⟩

theorem forward {r : Reservoir} (valid : FitsSlot r) :
    rank r < 1269 ∧ expand (rank r) = r := by
  obtain ⟨v,k⟩ := r
  change v < limit k at valid
  unfold rank
  dsimp only
  by_cases low : k ≤ 8
  · rw [limit,ite_eq_left low] at valid
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2) low
    have first : offset k + v < 511 := by rw [offset,ite_eq_left low];omega
    have log : (offset k+v+1).log2 = k := by
      have power := Nat.two_pow_pos k
      rw [offset,ite_eq_left low]
      have lower := (Nat.le_log2 (by omega)).mpr (show 2^k ≤ 2^k-1+v+1 by omega)
      have less := (Nat.log2_lt (by omega)).mpr
        (show 2^k-1+v+1 < 2^(k+1) by rw [Nat.pow_succ];omega)
      omega
    exact ⟨by omega,by simp [expand,first,log]⟩
  · rw [limit,ite_eq_right low] at valid
    have : k = 9 ∨ k = 10 ∨ k = 11 := by split at valid <;> first | omega | (split at valid <;> omega)
    rcases this with rfl|rfl|rfl <;> simp [expand,offset] at valid ⊢ <;>
      split <;> first | omega | (split <;> first | omega | (split <;> simp <;> omega))

theorem reverse {i : Nat} (ok : i < 1269) :
    FitsSlot (expand i) ∧ rank (expand i) = i := by
  by_cases first : i < 511
  · have nz : i+1 ≠ 0 := by omega
    have log : (i+1).log2 < 9 := (Nat.log2_lt nz).mpr (by omega)
    have bound : (i+1).log2 ≤ 8 := by omega
    have lower := Nat.log2_self_le nz
    have higher := Nat.lt_log2_self (n := i+1)
    rw [Nat.pow_succ] at higher
    have pos := Nat.two_pow_pos (i+1).log2
    simp only [FitsSlot,expand,first,↓reduceIte,limit,offset,bound,rank];omega
  · rw [expand,ite_eq_right first]
    split
    · simp [FitsSlot,rank,limit,offset];omega
    split <;> simp [FitsSlot,rank,limit,offset] <;> omega

def encode (r : Reservoir) := BitVec.ofNat 11 (rank r)
def decode (w : BitVec 11) := expand w.toNat

theorem roundtrip {r : Reservoir} (real : Reachable r) : decode (encode r) = r := by
  obtain ⟨small,left⟩ := forward ((exact r).mp real)
  rw [decode,encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : rank r < 2^11),left]

/-- Any code and decoder independent of symbol index and the other
    entries must distinguish at least 1,269 observable pairs. -/
theorem minimum {k : Nat} (put : Reservoir → BitVec k) (get : BitVec k → Reservoir)
    (correct : ∀ r, Reachable r → get (put r) = r) : 11 ≤ k := by
  let f (i : Fin 1269) := (put (expand i)).toNat
  have one (i : Fin 1269) : rank (get (put (expand i))) = i := by
    have inv := reverse i.isLt
    rw [correct _ ((exact _).mpr inv.1),inv.2]
  have inj (i j : Fin 1269) (h : f i = f j) : i = j := by
    have eq : put (expand i) = put (expand j) := BitVec.eq_of_toNat_eq h
    exact Fin.ext (by rw [← one i,← one j,eq])
  have need : 1269 ≤ 2^k :=
    (Numbering.numbers 1269 (by decide)).minimum f inj (2^k) (fun _ => BitVec.isLt _)
  apply Classical.byContradiction
  intro smaller
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 10)
  omega

end RCompress.Zstd.Huffman.Fields
