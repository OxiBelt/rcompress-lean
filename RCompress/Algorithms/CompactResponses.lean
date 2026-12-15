import RCompress.Cost.CurveRanks

namespace RCompress.Deflate.Describe.Number.Cache.Packed
open Joint

abbrev Bank := Array (BitVec 40)

def cached (xs : List Pair) : Curve :=
  let prices := Array.ofFn fun i : Fin 8 => evaluate i.val xs
  fun i => prices[i]?.join

def cellBits (bs : List Batch) (r s d : Nat) :=
  Cache.pack (cached (summaries bs r s d))

def bank (bs : List Batch) (r : Nat) : Bank :=
  Array.ofFn fun i : Fin 64 => cellBits bs r (i.val/8) (i.val%8)

def lookup (table : Bank) (s d l : Nat) :=
  lookup40 (table[8*s+d]?.getD 0) l

variable {b : Dynamic.Books} {r s d l : Nat}

theorem computed (xs : List Pair) (i : Nat) (le : i ≤ 7) :
    cached xs i = evaluate i xs := by
  simp [cached,show i < 8 by omega]

theorem exact_cell (count : Dynamic.CountsOK b) (a : r < 8) (bnd : s < 8)
    (c : d < 8) (small : l < 8) :
    lookup40 (cellBits (batches (input b)) r s d) l = Joint.zeros (batches (input b)) r s l d := by
  let bs := batches (input b)
  have sem : Limit (cached (summaries bs r s d)) := by
    obtain ⟨w,z,shape,u,v⟩ := fits (Nat.le_of_lt_succ a) (Nat.le_of_lt_succ bnd)
      (Nat.le_of_lt_succ c) count
    exact ⟨w,z,Cache.congr shape (fun _ le => (computed _ _ le).symm),u,v⟩
  rw [cellBits,correct sem (Nat.le_of_lt_succ small),computed _ _ (Nat.le_of_lt_succ small)]
  exact response _ _ _ _ small

theorem table (count : Dynamic.CountsOK b) (a : r < 8) (bnd : s < 8)
    (c : d < 8) (small : l < 8) :
    lookup (bank (batches (input b)) r) s d l = Joint.zeros (batches (input b)) r s l d := by
  have idx : 8*s+d < 64 := by omega
  have hi : (8*s+d)/8 = s := by omega
  have lo : (8*s+d)%8 = d := by omega
  simpa [lookup,bank,idx,hi,lo] using exact_cell count a bnd c small

end RCompress.Deflate.Describe.Number.Cache.Packed
