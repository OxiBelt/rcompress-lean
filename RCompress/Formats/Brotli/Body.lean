import RCompress.Formats.Brotli.Silent

/-!
Meta-block command semantics do not impose a step cap or require
nonempty transformed words. Finite executions are related to a total
parser with a lexicographic measure. A same-state, same-input loop
cannot unlock a new finite result.
-/
namespace RCompress.Brotli
open Wire

inductive Body (e : Environment) (c : Coding) :
    Categories → History → Nat → History → Bits → Prop where
  | endBlock {s : Categories} {h} : s.covered = true → Body e c s h 0 h []
  | command {s h k op a next finalState b} :
    0 < k → (plan e c s h k).accepts op a → op.sized →
    Applies e h op next → next.bytes.size ≤ h.bytes.size + k →
    Body e c op.categories next (k - (next.bytes.size - h.bytes.size)) finalState b →
    Body e c s h k finalState (a ++ b)

/-- List lengths are needed only in the rare case that neither output
    nor one of the finite counters makes progress. -/
def progress (before after : Nat) (s next : Categories) (bs rest : Bits) :=
  if before < after then true
  else if next.rank < s.rank then true
  else decide (rest.length < bs.length)

theorem progress_iff {before after : Nat} {s next : Categories} {bs rest : Bits} :
    progress before after s next bs rest = true ↔
    before < after ∨ next.rank < s.rank ∨ rest.length < bs.length := by
  unfold progress
  split <;> simp_all <;> grind

abbrev Execute := History → Nat → Instruction → Option History

/-- Compute size before handing over ownership. Keeping the old history
    alive until after the copy forces array sharing on every command. -/
@[noinline] def handoff (before : Nat) (exec : Execute) (h : History) (k : Nat) (op : Instruction) :=
  (before, exec h k op)

def runWith (exec : Execute) (e : Environment) (c : Coding) (s : Categories) (h : History) (k : Nat)
    (bs : Bits) : Option (History × Bits) :=
  if k = 0 then if s.covered then some (h,bs) else none
  else
    match _got : (plan e c s h k).run bs with
    | none => none
    | some (op,r) =>
      if op.sized then
        let step := handoff h.bytes.size exec h k op
        let before := step.1
        match step.2 with
        | none => none
        | some next =>
          if progress before next.bytes.size s op.categories bs r then
            runWith exec e c op.categories next (k - (next.bytes.size - before)) r
          else none
      else none
termination_by (k + bs.length,s.rank)
decreasing_by
  have short := Grammar.consumed _got
  have move := progress_iff.mp (by assumption :
    progress h.bytes.size next.bytes.size s op.categories bs r = true)
  simp only [handoff]
  by_cases size : k - (next.bytes.size - h.bytes.size) + r.length < k + bs.length
  · exact Prod.Lex.left _ _ size
  · have eq : k - (next.bytes.size - h.bytes.size) + r.length = k + bs.length := by omega
    rw [eq]
    exact Prod.Lex.right _ (by omega)

def run (e : Environment) := runWith (issue e) e

variable {e : Environment} {c : Coding} {s : Categories} {h result : History}
  {k : Nat} {bits rest : Bits}

theorem Body.size (spec : Body e c s h k result bits) :
    result.bytes.size = h.bytes.size + k := by
  induction spec with
  | endBlock => rfl
  | command _ _ _ action limit _ ih =>
    have := action.grows
    omega

theorem run_sound (e : Environment) (c : Coding) (s : Categories) (h : History)
    (k : Nat) (bits : Bits) (ok : run e c s h k bits = some (result,rest)) :
    ∃ front, Body e c s h k result front ∧ bits = front ++ rest := by
  rw [run,runWith] at ok
  split at ok
  next zero =>
    subst k
    split at ok
    next covered => cases ok; exact ⟨_,.endBlock covered,rfl⟩
    next => contradiction
  next pos =>
    split at ok
    next => contradiction
    next op r parsed =>
      split at ok
      next sized =>
        simp only [handoff] at ok
        split at ok
        next => contradiction
        next next issued =>
          by_cases advances : progress h.bytes.size next.bytes.size s op.categories bits r = true
          · simp only [advances,↓reduceIte] at ok
            have gate := (insertion_gate parsed).1
            obtain ⟨sem,limit⟩ := (issue_iff gate).mp issued
            have short := Grammar.consumed parsed
            have move := progress_iff.mp advances
            have dec : Prod.Lex (· < ·) (· < ·)
                (k-(next.bytes.size-h.bytes.size)+r.length,op.categories.rank)
                (k+bits.length,s.rank) := by
              by_cases size : k - (next.bytes.size - h.bytes.size) + r.length < k + bits.length
              · exact Prod.Lex.left _ _ size
              · have eq : k - (next.bytes.size - h.bytes.size) + r.length = k + bits.length := by omega
                rw [eq]
                exact Prod.Lex.right _ (by omega)
            obtain ⟨b,sub,tail⟩ := run_sound _ _ _ _ _ _ ok
            obtain ⟨a,cmd,front⟩ := (Grammar.run_iff ..).mp parsed
            exact ⟨_,.command (by omega) cmd sized sem limit sub,by rw [front,tail,List.append_assoc]⟩
          · simp [advances] at ok
      next => contradiction
termination_by (k + bits.length,s.rank)
decreasing_by assumption

theorem Body.complete (spec : Body e c s h k result bits) (rest : Bits) :
    run e c s h k (bits ++ rest) = some (result,rest) := by
  induction spec with
  | endBlock ok => rw [run,runWith];simp [ok]
  | @command s h k op a next finalState b pos cmd valid action limit _ ih =>
    have first := Grammar.run_append _ cmd (b ++ rest)
    have issued := (issue_iff (insertion_gate first).1).mpr ⟨action,limit⟩
    by_cases moves : progress h.bytes.size next.bytes.size s op.categories
        (a ++ (b ++ rest)) (b ++ rest) = true
    · unfold run at ih
      rw [List.append_assoc,run,runWith]
      simp only [Nat.ne_of_gt pos,↓reduceIte]
      split
      next none => rw [first] at none; contradiction
      next q r eq =>
        rw [first] at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        simp only [valid,↓reduceIte,handoff,issued,moves,ih]
    · have stuck := mt progress_iff.mpr moves
      have := action.grows
      simp only [List.length_append] at stuck
      have zero : a = [] := List.length_eq_zero_iff.mp (by omega)
      have same : next.bytes.size = h.bytes.size := by omega
      subst a
      obtain ⟨rfl,eq⟩ := unchanged cmd action same valid
      have eq' : op.categories = s := eq.resolve_right (by omega)
      simpa [eq'] using ih

theorem run_iff : run e c s h k bits = some (result,rest) ↔
    ∃ front, Body e c s h k result front ∧ bits = front ++ rest := by
  constructor
  · exact run_sound _ _ _ _ _ _
  · rintro ⟨_,ok,rfl⟩
    exact ok.complete _

end RCompress.Brotli
