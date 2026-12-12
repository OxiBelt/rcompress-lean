import RCompress.Formats.Zstd.FSE.Spread
import RCompress.Formats.Zstd.FSE.Table

namespace RCompress.Zstd.FSE

/-- Signed normalized frequencies. Minus one reserves a reset state. -/
abbrev Distribution := List Int

def regular (counts : Distribution) : List Nat :=
  counts.zipIdx.flatMap fun (p,s) => List.replicate p.toNat s

def rare (counts : Distribution) : List Nat :=
  counts.zipIdx.filterMap fun (p,s) => if p = -1 then some s else none

def placements (log : Nat) (counts : Distribution) : List (Nat × Nat) :=
  let special := rare counts
  let common := (spread log special.length).zip (regular counts)
  let endSlots := (List.range special.length).map (fun i => 2^log - (i+1))
  common ++ endSlots.zip special

def scatter (slots : Array Nat) (pairs : List (Nat × Nat)) :=
  pairs.foldl (fun a (i,s) => a.setIfInBounds i s) slots

theorem scatter_size (slots : Array Nat) (pairs : List (Nat × Nat)) :
    (scatter slots pairs).size = slots.size := by
  induction pairs generalizing slots with
  | nil => rfl
  | cons pair pairs ih =>
    change (scatter (slots.setIfInBounds pair.1 pair.2) pairs).size = _
    rw [ih, Array.size_setIfInBounds]

theorem scatter_miss {slots : Array Nat} {pairs : List (Nat × Nat)} {i : Nat}
    (missing : i ∉ pairs.map Prod.fst) : (scatter slots pairs)[i]? = slots[i]? := by
  induction pairs generalizing slots with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at missing
    change (scatter (slots.setIfInBounds pair.1 pair.2) pairs)[i]? = _
    rw [ih missing.2,Array.getElem?_setIfInBounds,ite_eq_right (Ne.symm missing.1)]

theorem scatter_hit {slots : Array Nat} {pairs : List (Nat × Nat)} {i s : Nat}
    (nodup : (pairs.map Prod.fst).Nodup) (pair : (i,s) ∈ pairs) (bound : i < slots.size) :
    (scatter slots pairs)[i]? = some s := by
  induction pairs generalizing slots with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nodup
    change (scatter (slots.setIfInBounds x.1 x.2) xs)[i]? = _
    rcases List.mem_cons.mp pair with rfl | inTail
    · rw [scatter_miss nodup.1,Array.getElem?_setIfInBounds]
      simp [bound]
    · exact ih nodup.2 inTail (by simpa using bound)

def symbols (log : Nat) (counts : Distribution) :=
  scatter (Array.replicate (2^log) 0) (placements log counts)

def shape (log : Nat) (masses : Array Nat) (s rank : Nat) : Cell :=
  ⟨s, (Split.normalized log (masses[s]?.getD 0)).span rank⟩

/-- Independent rank by counting all earlier equal symbols. -/
def reference (log : Nat) (masses : Array Nat) (ss : List Nat) : List Cell :=
  ss.mapIdx fun i s => shape log masses s ((ss.take i).count s)

/-- A linear pass with a mutable-by-value occurrence count per symbol. -/
def decorate (log : Nat) (masses seen : Array Nat) : List Nat → List Cell
  | [] => []
  | s :: ss =>
    let rank := seen[s]?.getD 0
    shape log masses s rank :: decorate log masses (seen.setIfInBounds s (rank+1)) ss

theorem decorate_at {ss : List Nat} {i s : Nat} (log : Nat) (masses seen : Array Nat)
    (mem : ss[i]? = some s) (bound : s < seen.size) :
    (decorate log masses seen ss)[i]? =
      some (shape log masses s (seen[s]?.getD 0 + (ss.take i).count s)) := by
  induction ss generalizing i seen with
  | nil => simp at mem
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at mem
      subst x
      simp [decorate]
    | succ i =>
      rw [decorate, List.getElem?_cons_succ, ih _ mem (by simpa using bound),
        Array.getElem?_setIfInBounds, List.take_succ_cons, List.count_cons]
      by_cases eq : x = s
      · subst x
        simp [bound, Nat.add_assoc, Nat.add_comm]
      · simp [eq]

theorem decorate_eq (log : Nat) (masses : Array Nat) (ss : List Nat)
    (bound : ∀ s ∈ ss, s < masses.size) :
    decorate log masses (Array.replicate masses.size 0) ss = reference log masses ss := by
  apply List.ext_getElem?
  intro i
  rw [reference,List.getElem?_mapIdx]
  cases mem : ss[i]? with
  | none =>
    have len : ∀ seen, (decorate log masses seen ss).length = ss.length := by
      intro seen
      clear bound mem
      induction ss generalizing seen <;> simp [decorate, *]
    rw [List.getElem?_eq_none (by rw [len]; exact List.getElem?_eq_none_iff.mp mem)]
    rfl
  | some s =>
    have lt := bound s (List.mem_of_getElem? mem)
    rw [decorate_at log _ _ mem (by simpa using lt)]
    simp [lt]

def build (log : Nat) (counts : Distribution) : Table :=
  let ss := symbols log counts
  let masses := (counts.map Int.natAbs).toArray
  ⟨log, (decorate log masses (Array.replicate masses.size 0) ss.toList).toArray⟩

theorem build_size (log : Nat) (counts : Distribution) :
    (build log counts).cells.size = 2^log := by
  have len (ss : List Nat) (masses seen : Array Nat) :
      (decorate log masses seen ss).length = ss.length := by
    induction ss generalizing seen <;> simp [decorate, *]
  simp [build,len,symbols,scatter_size]

/-- RFC 8878 §3.1.1.3.2.2, normalized masses in symbol order. -/
def defaultLL : Distribution :=
  [4,3] ++ List.replicate 11 2 ++ [1,1,1] ++ List.replicate 9 2 ++
    [3,2,1,1,1,1,1,-1,-1,-1,-1]

def defaultML : Distribution :=
  [1,4,3] ++ List.replicate 6 2 ++ List.replicate 37 1 ++ List.replicate 7 (-1)

def defaultOF : Distribution :=
  List.replicate 6 1 ++ [2,2,2] ++ List.replicate 15 1 ++ List.replicate 5 (-1)

def llTable := build 6 defaultLL
def mlTable := build 6 defaultML
def ofTable := build 5 defaultOF

theorem default_masses :
    (defaultLL.map Int.natAbs).sum = 64 ∧ (defaultML.map Int.natAbs).sum = 64 ∧
    (defaultOF.map Int.natAbs).sum = 32 ∧ defaultLL.length = 36 ∧
    defaultML.length = 53 ∧ defaultOF.length = 29 := by decide +kernel

end RCompress.Zstd.FSE
