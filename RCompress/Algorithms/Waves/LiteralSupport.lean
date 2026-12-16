import RCompress.Reference.Scalar

namespace RCompress.LZ.Wave.Alphabet

/-- Bytes supplied directly, independent of the output positions
    represented by backwards references. -/
def literals (ts : List Token) : Bytes := ts.filterMap fun
  | .lit b => some b
  | .copy .. => none

variable {p : Limits} {h out : Bytes} {ts : List Token} {b : UInt8} {d : Nat}

theorem origin (ok : Copy h d out) (hit : b ∈ out) : b ∈ h := by
  obtain ⟨pos,avail,eq⟩ := ok
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp hit
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have live := (List.getElem?_eq_some_iff.mp atI).choose
    rw [eq i live] at atI
    by_cases old : h.length-d+i < h.length
    · rw [List.getElem?_append_left old] at atI
      exact List.mem_of_getElem? atI
    · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at atI
      exact ih _ (by omega) atI

theorem support (ok : Expands p h ts out) (b : UInt8) :
    b ∈ h ++ out ↔ b ∈ h ++ literals ts := by
  induction ok with
  | nil => rfl
  | @cons h t ts first rest step _ ih =>
    rw [← List.append_assoc,ih,List.append_assoc]
    cases t with
    | lit c =>
      rw [show first = [c] from step]
      rfl
    | copy d n =>
      have covered : b ∈ first → b ∈ h := origin step.2.2
      simp only [List.mem_append,literals,List.filterMap_cons]
      change (b ∈ h ∨ b ∈ first ∨ b ∈ literals ts) ↔ b ∈ h ∨ b ∈ literals ts
      exact ⟨fun z => z.elim Or.inl (fun k => k.imp_left covered),
        fun z => z.imp_right Or.inr⟩

theorem closed (ok : Expands p [] ts out) (b : UInt8) :
    b ∈ out ↔ b ∈ literals ts := support ok b

theorem extracted (ok : Expands p h ts out) : (literals ts).Sublist out := by
  induction ok with
  | nil => exact .slnil
  | @cons h t ts first rest step _ ih =>
    cases t with
    | lit c =>
      rw [show first = [c] from step]
      exact .cons_cons c ih
    | copy d n => exact ih.trans (List.sublist_append_right first rest)

def single (xs : Bytes) := xs.all (· == xs.headD 0)

theorem criterion (xs : Bytes) : single xs ↔ ∃ c, ∀ x ∈ xs, x = c := by
  cases xs with
  | nil => exact iff_of_true rfl ⟨0,fun _ h => by contradiction⟩
  | cons b xs =>
    simp only [single,List.all_eq_true,List.headD_cons,beq_iff_eq]
    refine ⟨fun all => ⟨b,all⟩,?_⟩
    rintro ⟨c,all⟩ x hit
    exact (all _ hit).trans (all _ List.mem_cons_self).symm

theorem mono (ok : Expands p [] ts out) :
    single out = single (literals ts) := by
  apply Bool.eq_iff_iff.mpr
  simp only [criterion,closed ok]

def seeded : List Token := [.lit 1,.lit 1,.copy 3 3]

theorem boundary :
    Expands ⟨3,3,8⟩ [0] seeded [1,1,0,1,1] ∧
    single [1,1,0,1,1] = false ∧ single (literals seeded) = true := by
  rw [← decode_iff];decide +kernel

end RCompress.LZ.Wave.Alphabet
