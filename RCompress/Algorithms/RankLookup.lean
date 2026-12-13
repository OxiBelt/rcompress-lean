import RCompress.Formats.Zstd.Huffman.RankFields

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

def bands (b : Book) :=
  ((List.range b.depth).map fun k => band b.widths (k+1)).toArray

def get (a : Array Band) (k : Nat) := a[k-1]?.getD ⟨0,0⟩

variable {b : Book} {i k : Nat}

theorem get_eq (lo : 0 < k) (hi : k ≤ b.depth) :
    get (bands b) k = band b.widths k := by
  rw [get,bands,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega)]
  simp [Nat.sub_add_cancel lo]

/-- All absent entries may share the first unused identifier. -/
def idOf (ls : List Nat) (i : Nat) :=
  if width ls i = 0 then deep ls 1 else serial ls i

theorem idRange (ok : Rich b) (inside : i < b.widths.length) :
    idOf b.widths i < 256 := by
  have small := smallID inside ok.1.2.1
  rw [idOf];split
  next zero =>
    have le := (interval inside).1
    rw [zero] at le;exact Nat.lt_of_le_of_lt le small
  next => exact small

theorem test (ok : Rich b) (inside : i < b.widths.length) (lo : 0 < k) (hi : k ≤ b.depth) :
    idOf b.widths i ≤ (get (bands b) k).maxID.toNat ↔ k ≤ width b.widths i := by
  rw [get_eq lo hi]
  have full := maxID ok hi
  obtain ⟨lower,upper⟩ := interval inside
  rw [idOf];split
  next empty => have := decreasing b.widths (k := 1) lo;omega
  next =>
    by_cases le : k ≤ width b.widths i
    · have := decreasing b.widths le;omega
    · have := decreasing b.widths (show width b.widths i + 1 ≤ k by omega);omega

def locate (a : Array Band) (v : Nat) (l h : Nat) : Nat → Nat
  | 0 => l
  | n+1 =>
    if h ≤ l then l
    else
      let mid := (l+h+1)/2
      if v ≤ (get a mid).maxID.toNat then locate a v mid h n else locate a v l (mid-1) n

theorem found (ok : Rich b) (inside : i < b.widths.length) {l h n : Nat}
    (lo : l ≤ width b.widths i) (hi : width b.widths i ≤ h)
    (cap : h ≤ b.depth) (span : h-l < 2^n) :
    locate (bands b) (idOf b.widths i) l h n = width b.widths i := by
  induction n generalizing l h with
  | zero => rw [locate];omega
  | succ n ih =>
    rw [Nat.pow_succ] at span
    rw [locate]
    split
    · omega
    next more =>
      dsimp only
      have cond := test ok inside (k := (l+h+1)/2) (by omega) (by omega)
      split
      next high => exact ih (cond.mp high) hi cap (by omega)
      next low =>
        have bound := mt cond.mpr low
        exact ih lo (by omega) (by omega) (by omega)

theorem atMostFour (ok : Rich b) (inside : i < b.widths.length) :
    locate (bands b) (idOf b.widths i) 0 b.depth 4 = width b.widths i := by
  have le := b.ok.2 _ (List.getElem_mem inside)
  exact found ok inside (Nat.zero_le _) (by simpa [width,inside]) (Nat.le_refl _)
    (by have := ok.1.1;omega)

end RCompress.Zstd.Huffman.Fields
