import RCompress.Formats.Zstd.Report.ZstdFault

namespace RCompress.Zstd.Report
open Wire Incremental SplitReplay

def choose (p : Policy) (id : Nat) : Result Dictionary :=
  if permittedId p id then
    match p.dictionary id with
    | none => if id = 0 then .ok emptyDictionary else .error (.missing id)
    | some d =>
      if id = 0 ∨ id = d.id then .ok d else .error (.dictionary id d.id)
  else .error (.reserved id)

def start (p : Policy) (k : Nat) : Option Header → Result (State × Bytes)
  | none => .ok (⟨k,.frames true⟩,[])
  | some h => do
    if h.window ≤ p.maxWindow then
      let d ← choose p h.dictionary
      let s := Session.mk h (source p h d) d.tracks (LZ.Ring.create 0) 0 XXH.start
      return (⟨k,.payload s⟩,[])
    else .error (.window h.window p.maxWindow)

theorem choose_eq (p : Policy) (id : Nat) :
    (choose p id).toOption = chooseDictionary p id := by
  rw [choose,chooseDictionary];split
  · cases p.dictionary id <;> dsimp only <;> split <;> rfl
  · rfl

theorem start_eq (p : Policy) (k : Nat) (h : Option Header) :
    (start p k h).toOption = Incremental.begin p k h := by
  cases h with
  | none => rfl
  | some h =>
    rw [start,Incremental.begin]
    split
    · rw [bind,choose_eq];rfl
    · rfl

variable {p : Policy} {id asked found k : Nat} {h : Header}

theorem tooWide : start p k (some h) = .error (.window h.window p.maxWindow) ↔
    p.maxWindow < h.window := by
  rw [start];split
  next enough =>
    have no : ∀ d, choose p h.dictionary ≠ .error (.window h.window d) := by
      intro d;rw [choose];split
      · cases p.dictionary h.dictionary <;> dsimp only <;> split <;> simp
      · simp
    cases hit : choose p h.dictionary with
    | ok => exact ⟨fun impossible => by contradiction,fun lt => (Nat.not_lt_of_ge enough lt).elim⟩
    | error err =>
      have neq : err ≠ .window h.window p.maxWindow := fun eq => no _ (eq ▸ hit)
      exact ⟨fun eq => (neq (Except.error.inj eq)).elim,fun lt => (Nat.not_lt_of_ge enough lt).elim⟩
  next => simp;omega

theorem reserved : choose p id = .error (.reserved id) ↔ permittedId p id = false := by
  rw [choose];split
  · cases p.dictionary id <;> dsimp only <;> split <;> simp_all
  · simp_all

theorem missing : choose p id = .error (.missing id) ↔
    permittedId p id = true ∧ id ≠ 0 ∧ p.dictionary id = none := by
  rw [choose];split
  · cases p.dictionary id <;> dsimp only <;> split <;> simp_all
  · simp_all

theorem mismatch : choose p asked = .error (.dictionary asked found) ↔
    permittedId p asked = true ∧ asked ≠ 0 ∧ asked ≠ found ∧
      ∃ d, p.dictionary asked = some d ∧ d.id = found := by
  rw [choose];split
  · cases p.dictionary asked <;> dsimp only <;> split <;> simp_all <;> grind
  · simp_all

end RCompress.Zstd.Report
