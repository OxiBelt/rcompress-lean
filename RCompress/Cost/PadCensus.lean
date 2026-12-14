import RCompress.Algorithms.PadMinimum

namespace RCompress.Deflate.Splice.Pad
open Wire Align

def patterns (p : Nat) :=
  (List.range (2^padding p)).map (low (padding p))

theorem full {h : Bits} {p : Nat} :
    h ∈ patterns p ↔ h.length = padding p := by
  constructor
  · intro hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact low_length ..
  · intro len
    rw [patterns,← len]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (value_bound h),low_value h⟩

theorem once (p : Nat) : (patterns p).Nodup := by
  rw [patterns,List.Nodup,List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j left right lt eq
  have h := congrArg value eq
  rw [value_low (List.mem_range.mp left),value_low (List.mem_range.mp right)] at h
  omega

def total (cap : Nat) := ((List.range 8).map (fun p =>
  (patterns p).countP (fun h => (pick p cap h).isSome))).sum

def safe (p cap : Nat) (h : Bits) :=
  match pick p cap h with
  | none => true
  | some m => decide (charge p m ≤ 95 ∧ p + charge p m ≤ 96)

theorem admitted : total 0 = 1 ∧ total 1 = 66 ∧ total 2 = 71 ∧ total 3 = 71 :=
  by decide +kernel

theorem anyCap (cap : Nat) : total cap = if cap = 0 then 1 else if cap = 1 then 66 else 71 := by
  obtain ⟨a,b,c,d⟩ := admitted
  by_cases small : cap ≤ 2
  · have : cap = 0 ∨ cap = 1 ∨ cap = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  have same (p : Nat) (h : Bits) : pick p cap h = pick p 3 h := by
    rw [canonical,canonical p 3,show min cap 3 = 3 by omega];rfl
  rw [ite_eq_right (by omega : cap ≠ 0),ite_eq_right (by omega : cap ≠ 1),← d]
  simp only [total,same]

theorem limits : (List.range 8).all fun p =>
    (List.range 4).all (fun cap => (patterns p).all (safe p cap)) := by decide +kernel

theorem room {p cap : Nat} {h : Bits} {m : Method} (pos : h.length = padding p)
    (hit : pick p cap h = some m) :
    charge p m ≤ 95 ∧ p%8+charge p m ≤ 96 := by
  have size : h.length = padding (p%8) := by simp [pos,padding]
  have test := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp limits _ (List.mem_range.mpr (Nat.mod_lt p (by decide : 0 < 8))))
    (min cap 3) (List.mem_range.mpr (by omega))) h (full.mpr size)
  rw [safe,← canonical p cap h,hit] at test
  rw [prices]
  exact of_decide_eq_true test

def expensive : Bits := [false,false,true,true,true,true,true]

theorem tight :
    pick 1 1 expensive = some .tree ∧ charge 1 .tree = 95 ∧
    pick 6 1 [false,false] = some .raw ∧ charge 6 .raw = 42 ∧ Align.cost 6 = 10 := by
  decide +kernel

end RCompress.Deflate.Splice.Pad
