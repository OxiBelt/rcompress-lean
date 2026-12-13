import RCompress.Algorithms.CRCSplit
import RCompress.Checksum.Endpoint

namespace RCompress.CRC.Project

def row (r i : Nat) := ((List.range 256).map (entry r i)).toArray
def stripe (r : Nat) := ((List.range 4).map (row r)).toArray
def bank := ((List.range 3).map fun k => stripe (k+1)).toArray

def read (r i x : Nat) :=
  (((bank[r-1]?.getD #[])[i]?.getD #[])[x]?.getD 0)

theorem row_size (r i : Nat) : (row r i).size = 256 := by simp [row]
theorem stripe_size (r : Nat) : (stripe r).size = 4 := by simp [stripe]
theorem bank_size : bank.size = 3 := by simp [bank]

theorem correct {r : Nat} (pos : 0 < r) (lt : r ≤ 3) :
    ∀ i < 4, ∀ x < 256, read r i x = entry r i x := by
  intro i hi x hx
  simp only [read,bank,stripe,row,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range hi,List.getElem?_range hx,List.getElem?_range (show r-1 < 3 by omega),
    Option.map_some,Option.getD_some,Nat.sub_add_cancel pos]

def answer (d r : Nat) (p s : Word) :=
  (p >>> (8*r)) ^^^ gather (read r) d s

def parallel : LZ.Restore Word := ⟨4,answer⟩

theorem applies (seed : Word) : parallel.Valid (run seed) := by
  intro h xs r pos lt small
  change xs.length ≤ 4 at small
  rw [append,append,parallel]
  simp only [answer]
  rw [refines (r := r) (fun i le => correct pos (by omega) i (by omega)),
    ← separated (Nat.le_of_lt lt),recover xs _ small (Nat.le_of_lt lt)]

end RCompress.CRC.Project
