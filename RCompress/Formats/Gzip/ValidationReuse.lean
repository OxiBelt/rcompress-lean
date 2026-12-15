import RCompress.Formats.Gzip.ValidationWorst

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

def rest (n : Nat) (y l : Option UInt8) : Reader :=
  .ask 3 fun h =>
    let d := amount (l.getD 0) (h.getD 0)
    if y.getD 0 ≠ 0 ∧ 4+d ≤ n then walk (4+d) (n-(4+d)) (n-1) else .done false

theorem open_baseline {n : Nat} (ok : 4 ≤ n) :
    baseline n = .ask 1 (fun y => .ask 2 (rest n y)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [baseline,walk,ite_eq_right (by omega)]
    simp only [Nat.zero_add]
    rfl

def attempt (l : UInt8) (a : Array UInt8) (n : Nat) (y lo : Option UInt8) :=
  let backup := rest n y lo
  if y = a[1]? ∧ lo = a[2]? then guided a backup (inner l)
  else backup

def reuse (l : UInt8) :=
  let a := (bytes (layout l 0)).toArray
  Reader.ask 1 (fun y => .ask 2 (attempt l a a.size y))

theorem spent (a : Array UInt8) (backup : Reader) (s : List Nat) (bs : Bytes) :
    ((guided a backup s).run bs).2.length ≤ (backup.run bs).2.length+s.length := by
  induction s with
  | nil => simp [guided,Reader.run]
  | cons i s ih =>
    rw [guided,Reader.run]
    split <;> simp only [List.length_cons] <;> omega

theorem land (l : UInt8) (bs : Bytes) :
    ((reuse l).run bs).2.length ≤
      ((baseline (bytes (layout l 0)).length).run bs).2.length+765 := by
  have ok : 4 ≤ (bytes (layout l 0)).length := by rw [extent];omega
  simp only [reuse,open_baseline ok,Reader.run,List.size_toArray,List.length_cons,attempt]
  split
  · have h := spent (bytes (layout l 0)).toArray
      (rest (bytes (layout l 0)).length bs[1]? bs[2]?) (inner l) bs
    rw [size_inner] at h
    omega
  · omega

end RCompress.Gzip.Subfields.Check.Fan

namespace RCompress.Gzip.Subfields.Check.Fan
open Wire.Observation

theorem agreement {l : UInt8} {bs : Bytes}
    (early : bs[1]? = (bytes (layout l 0))[1]? ∧ bs[2]? = (bytes (layout l 0))[2]?)
    (later : Agree (inner l) (bytes (layout l 0)) bs) : Agree (sites l) (bytes (layout l 0)) bs := by
  intro i mem
  change i ∈ [1,2] ++ inner l at mem
  rcases List.mem_append.mp mem with first|after
  · simp at first
    rcases first with rfl|rfl
    · exact early.1.symm
    · exact early.2.symm
  · exact later _ after

theorem correct (l : UInt8) : (reuse l).Correct (bytes (layout l 0)).length := by
  intro bs size
  have base := baseline_correct _ bs size
  have ok : 4 ≤ (bytes (layout l 0)).length := by rw [extent];omega
  rw [open_baseline ok] at base
  simp only [Reader.run] at base
  simp only [reuse,Reader.run,List.size_toArray,attempt,List.getElem?_toArray]
  split
  next early =>
    by_cases same : Agree (inner l) (bytes (layout l 0)) bs
    · have cert := (origin (self (proof l 0))).mp (proof l 0)
      rw [follows _ same,cert bs size (agreement early same)]
      exact (self (proof l 0)).symm
    · rw [fallback _ same]
      exact base
  next => exact base

theorem path (l h : UInt8) :
    (reuse l).run (bytes (layout l h)) = (true,sites l) := by
  have matchAll := stable l h
  have id := matchAll 1 (List.mem_append.mpr (.inl (by simp)))
  have low := matchAll 2 (List.mem_append.mpr (.inl (by simp)))
  have agree : Agree (inner l) (bytes (layout l 0)) (bytes (layout l h)) :=
    fun _ mem => matchAll _ (List.mem_append.mpr (.inr mem))
  simp only [reuse,Reader.run,attempt,List.getElem?_toArray]
  rw [ite_eq_left ⟨id.symm,low.symm⟩,follows _ agree]
  rfl

theorem improves (l : UInt8) : Improves l (reuse l) := by
  refine ⟨correct l,?_⟩
  rw [path];simp only [sites_count];decide

theorem uniform (l : UInt8) : Uniform l (reuse l) 765 := by
  intro ys valid size
  have h := land l (bytes ys)
  rw [← size,baseline_count valid.1] at h
  exact h

theorem minimax {l : UInt8} (ok : l.toNat ≤ 251) (loss : Nat) :
    (∃ p, Improves l p ∧ Uniform l p loss) ↔ 765 ≤ loss := by
  constructor
  · rintro ⟨p,gain,le⟩;exact uniform_lower ok gain le
  · intro le
    refine ⟨reuse l,improves l,?_⟩
    intro xs good size
    exact Nat.le_trans (uniform l xs good size) (Nat.add_le_add_left le _)

end RCompress.Gzip.Subfields.Check.Fan
