import RCompress.Formats.Brotli.Snapshots.ExactCardinality

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

/-- The decoder knows the length and incoming state and receives only
    the fixed-width index. It has no access to the original word. -/
def Stores (n : Nat) (q : State) (b : Nat) :=
  ∃ save : Bytes → Fin (2^b), ∃ load : Fin (2^b) → Pair,
    ∀ xs : Bytes, xs.length = n → load (save xs) = observe q xs

def oracleIndex (n : Nat) (q : State) (b : Nat) (xs : Bytes) : Fin (2^b) :=
  ⟨(language n q).idxOf (observe q xs) % 2^b,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def oracleLookup (n : Nat) (q : State) {b : Nat} (i : Fin (2^b)) : Pair :=
  (language n q)[i.val]?.getD ([],[])

theorem capacity (n : Nat) (q : State) (b : Nat) :
    Stores n q b ↔ mass n q ≤ 2^b := by
  constructor
  · rintro ⟨save,load,correct⟩
    have sub : language n q ⊆ (List.finRange (2^b)).map load := by
      intro p h
      obtain ⟨xs,len,rfl⟩ := (mem_iff ..).mp h
      exact List.mem_map.mpr ⟨_,List.mem_finRange _,correct xs len⟩
    simpa [mass] using (distinct n q).length_le_of_subset sub
  · intro small
    refine ⟨oracleIndex n q b,oracleLookup n q,?_⟩
    intro xs len
    have mem := (mem_iff n q _).mpr ⟨xs,len,rfl⟩
    have lt := List.idxOf_lt_length_of_mem mem
    simp only [oracleLookup,oracleIndex,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small),
      List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_idxOf]

def bits (m : Nat) := if m ≤ 1 then 0 else (m-1).log2+1

theorem width (m b : Nat) : bits m ≤ b ↔ m ≤ 2^b := by
  rw [bits]
  split
  · have := Nat.two_pow_pos b;omega
  · rw [Nat.succ_le_iff,Nat.log2_lt (by omega : m-1 ≠ 0)];omega

theorem sharp (n : Nat) {q : State} (ok : Valid q) (b : Nat) :
    Stores n q b ↔ bits (read (counts n) q) ≤ b := by
  rw [capacity,countsEq n ok,width]

theorem fresh (b : Nat) :
    (∀ n, n ≤ 31 → Stores n (0,0) b) ↔ 42 ≤ b := by
  have v : bits 4063779142687 = 42 := by decide +kernel
  constructor
  · intro h
    have fit := (capacity ..).mp (h 31 (Nat.le_refl _))
    rwa [initial,←width,v] at fit
  · intro h n le
    rw [capacity]
    exact Nat.le_trans (initialBound le) ((width ..).mp (by rwa [v]))

theorem conditioned (b : Nat) :
    (∀ n, n ≤ 31 → ∀ q, Valid q → Stores n q b) ↔ 43 ≤ b := by
  have v : bits 5517124793541 = 43 := by decide +kernel
  constructor
  · intro h
    have fit := (capacity ..).mp (h 31 (Nat.le_refl _) (0,1) ⟨by decide,by decide⟩)
    rwa [delayed,←width,v] at fit
  · intro h n le q ok
    rw [capacity]
    exact Nat.le_trans (largest ok le) ((width ..).mp (by rwa [v]))

end RCompress.Brotli.Snapshots
