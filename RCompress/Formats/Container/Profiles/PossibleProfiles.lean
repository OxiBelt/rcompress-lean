import RCompress.Formats.Container.Profiles.ProfileAnswers
import RCompress.Formats.Container.Profiles.OneConvention

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

/-- Exactly one convention can work. The boolean asks whether ignoring
    trailing padding is required for that convention. -/
inductive Verdict where
  | neither
  | accepts (mode : Convention) (needsPadding : Bool)
  deriving Repr,BEq,DecidableEq

def Verdict.allows (p : Profile) : Verdict → Bool
  | .neither => false
  | .accepts mode need => decide (mode = p.convention) && (!need || p.paddingAfterFooter)

def choose (declared want : Bool) := if declared = want then Convention.main else .ordering

def verdict (q : Scores) :=
  if q.small then Verdict.accepts (choose q.declared false) false
  else if q.large then .accepts (choose q.declared true) q.lastPad
  else .neither

def config (q : Scores) (want : Bool) := Profile.mk (choose q.declared want) true

theorem forSmall (q : Scores) : q.read (config q false) = q.small := by
  rcases q with ⟨_|_,_,_,_⟩ <;> rfl

theorem forLarge (q : Scores) : q.read (config q true) = q.large := by
  rcases q with ⟨_|_,_,_,_⟩ <;> simp [Scores.read,config,choose,extended]

theorem exclusiveScores {f : Frame} {xs : Bytes} (ok : f.WireWord xs) :
    ¬ ((scores f).small = true ∧ (scores f).large = true) := by
  rintro ⟨a,b⟩
  have one := (layoutAnswer ok _).mp ((forSmall _).trans a)
  have two := (layoutAnswer ok _).mp ((forLarge _).trans b)
  have same := conventionUnique ⟨ok,one⟩ ⟨ok,two⟩
  change choose (scores f).declared false = choose (scores f).declared true at same
  cases e : (scores f).declared <;> simp [e,choose] at same

theorem collapse (q : Scores) (no : ¬(q.small = true ∧ q.large = true)) (p : Profile) :
    (verdict q).allows p = q.read p := by
  rcases q with ⟨_|_,_|_,_|_,_|_⟩ <;> rcases p with ⟨_|_,_|_⟩ <;>
    first | decide | exact False.elim (no ⟨rfl,rfl⟩)

theorem exactVerdict {f : Frame} {xs : Bytes} (wire : f.WireWord xs) (p : Profile) :
    (verdict (scores f)).allows p ↔ Structure p f xs := by
  rw [collapse _ (exclusiveScores wire),layoutAnswer wire,Structure,and_iff_right wire]

end RCompress.Container.Profiles
