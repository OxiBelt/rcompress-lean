import RCompress.Formats.Zstd.Catalogue.InstalledPolicy

import RCompress.Formats.Zstd.Report.ZstdStart

namespace RCompress.Zstd.Catalogue

variable {c : Contract} {es : List Entry} {t : Book} {id : Nat} {d : Dictionary}

theorem reportOk (hit : compile c es = .ok t) :
    Report.choose (installedPolicy c t) id = .ok d ↔ Resolves c es id d := by
  rw [← selectIff hit,← Report.choose_eq]
  cases Report.choose (installedPolicy c t) id <;> simp [Except.toOption]

theorem reportReserved (c : Contract) (t : Book) (id : Nat) :
    Report.choose (installedPolicy c t) id = .error (.reserved id) ↔ ¬ Acknowledged c id := by
  rw [Report.reserved,installedPolicy,← permitted c (fun i => t[i]?) id]
  simp

theorem reportMissing (hit : compile c es = .ok t) :
    Report.choose (installedPolicy c t) id = .error (.missing id) ↔
      Acknowledged c id ∧ id ≠ 0 ∧ id ∉ es.map Entry.slot := by
  rw [Report.missing,installedPolicy,permitted,← missing hit]
  rfl

theorem neverMismatch (hit : compile c es = .ok t) (found : Nat) :
    Report.choose (installedPolicy c t) id ≠ .error (.dictionary id found) := by
  intro failure
  obtain ⟨_,pos,ne,d,ok,eq⟩ := Report.mismatch.mp failure
  have mem := ((complete hit).2.2 id d).mp ok
  exact ne (((known mem).2.resolve_left pos).trans eq)

def request (c : Contract) (t : Book) (id : Nat) : Report.Result Dictionary :=
  match lookup t id with
  | some d => .ok d
  | none =>
    if permittedId (installedPolicy c t) id then .error (.missing id)
    else .error (.reserved id)

theorem requestEq (hit : compile c es = .ok t) (id : Nat) :
    request c t id = Report.choose (installedPolicy c t) id := by
  rw [request]
  cases found : lookup t id with
  | some d => exact ((reportOk hit).mpr ((lookupIff hit).mp found)).symm
  | none =>
    have outside : id ≠ 0 ∧ t[id]? = none := by
      unfold lookup at found
      cases step : t[id]? with
      | some => simp [step] at found
      | none =>
        rw [step] at found
        exact ⟨by intro eq;simp [eq] at found,rfl⟩
    dsimp only
    split
    next yes => exact (Report.missing.mpr ⟨yes,outside⟩).symm
    next no => exact (Report.reserved.mpr (by simpa using no)).symm

end RCompress.Zstd.Catalogue
