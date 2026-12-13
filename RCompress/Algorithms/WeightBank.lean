import RCompress.Formats.Zstd.Huffman.DyadicCosts

namespace RCompress.Zstd.Huffman.Dyadic
open Wire PrefixCode

def early : List Nat := [3,3,3,3,4,4,4,4,4,4,4,4]
def middle : List Nat := [4,4,4,4,3,3,3,3,4,4,4,4]
def late : List Nat := [4,4,4,4,4,4,4,4,3,3,3,3]

theorem early_ok : Full early :=
  ⟨rfl,by intro x m;simp [early] at m;omega,by decide +kernel⟩
theorem middle_ok : Full middle :=
  ⟨rfl,by intro x m;simp [middle] at m;omega,by decide +kernel⟩
theorem late_ok : Full late :=
  ⟨rfl,by intro x m;simp [late] at m;omega,by decide +kernel⟩

theorem charges {x : Nat} (lt : x < 12) :
    width early x + width middle x + width late x = 11 := by
  exact (show ∀ i : Fin 12, width early i + width middle i + width late i = 11 by decide)
    ⟨x,lt⟩

variable {ws ls : List Nat}

theorem three {xs : List Nat} (live : ∀ s ∈ xs, s < 12) :
    bill early xs + bill middle xs + bill late xs = 11*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp live
    have one := charges first
    specialize ih tail
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem legal (live : ∀ s ∈ ws, s < 12) : ∀ s ∈ charged ws, s < 12 :=
  fun i mem => live i (List.mem_of_mem_take mem)

theorem length (short : ws.length ≤ 255) : (charged ws).length ≤ 253 := by
  rw [charged,List.length_take];omega

theorem total (live : ∀ s ∈ ws, s < 12) (short : ws.length ≤ 255) :
    cost early ws + cost middle ws + cost late ws ≤ 2783 := by
  unfold cost;rw [three (legal live)]
  have := length short;omega

def train (ws : List Nat) := PM.dense (histogram 12 (charged ws)) 5

theorem train_ok (ws : List Nat) : Full (train ws) := by
  have ok := PM.dense_ok (weights := histogram 12 (charged ws)) (b := 5)
    (by decide) (by rw [histogram_size];decide)
  simp only [histogram_size,show ¬12 ≤ 1 by decide,↓reduceIte] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2⟩

theorem optimal (live : ∀ s ∈ ws, s < 12) (ok : Full ls) : cost (train ws) ws ≤ cost ls ws := by
  have best := PM.dense_min (weights := histogram 12 (charged ws)) (by decide : 0 < 5)
    (by rw [histogram_size];decide) (ok.size.trans (histogram_size ..).symm)
    ok.fits (fun _ m => (ok.active _ m).1)
  rw [histogram_price _ (legal live),histogram_price _ (legal live)] at best
  exact best

theorem upper (live : ∀ s ∈ ws, s < 12) (short : ws.length ≤ 255) :
    cost (train ws) ws ≤ 927 := by
  have := total live short
  have := optimal live early_ok
  have := optimal live middle_ok
  have := optimal live late_ok
  omega

theorem trainedSize (live : ∀ s ∈ ws, s < 12) (short : ws.length ≤ 255) :
    size (train ws) ws ≤ 126 := by
  have := upper live short
  have := header (train_ok ws)
  unfold size;omega

theorem headerA : (describe early).bytes.length = 6 := by decide +kernel
theorem headerB : (describe middle).bytes.length = 7 := by decide +kernel
theorem headerC : (describe late).bytes.length = 7 := by decide +kernel

def pair (a b ws : List Nat) := if size a ws ≤ size b ws then a else b

theorem pair_ok {a b : List Nat} (ha : Full a) (hb : Full b) (ws : List Nat) :
    Full (pair a b ws) := by unfold pair;split <;> assumption

theorem pair_min (a b ws : List Nat) :
    size (pair a b ws) ws = min (size a ws) (size b ws) := by
  unfold pair;split <;> omega

def bank (ws : List Nat) := pair early (pair middle late ws) ws

theorem bank_ok (ws : List Nat) : Full (bank ws) :=
  pair_ok early_ok (pair_ok middle_ok late_ok ws) ws

theorem bank_size (live : ∀ s ∈ ws, s < 12) (short : ws.length ≤ 255) :
    size (bank ws) ws ≤ 124 := by
  have := total live short
  rw [bank,pair_min,pair_min,size,size,size,headerA,headerB,headerC]
  omega

end RCompress.Zstd.Huffman.Dyadic
