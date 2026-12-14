import RCompress.Algorithms.JoinEdge

namespace RCompress.Deflate.Splice.Align

/-- Recover a concrete sequence from an independently checked
    schedule. The argument position counts meaningful bits. -/
def play (p : Nat) : List Chunk → List Action → Option (List Piece × Bill)
  | [],[] => some ([],⟨p,0,0⟩)
  | x::xs,a::acts => do
    if a ∈ menu p then
      let filler := pieces p a
      let (tail,v) ← play (jump p x a) xs acts
      return (filler++x.data++tail,v.pay (work x (endAt p filler)) filler.length)
    else none
  | _,_ => none

variable {p : Nat} {xs : List Chunk} {acts : List Action} {out : List Piece} {v : Bill}

theorem checked (r : Dynamic.Rule) (hit : play p xs acts = some (out,v)) :
    Plan r compact p xs out v := by
  induction xs generalizing p acts out v with
  | nil =>
    cases acts with
    | nil => cases hit;exact .finish .nil rfl
    | cons => contradiction
  | cons x xs ih =>
    cases acts with
    | nil => contradiction
    | cons a acts =>
      rw [play] at hit
      split at hit
      next permitted =>
        obtain ⟨⟨ys,w⟩,got,done⟩ := Option.bind_eq_some_iff.mp hit
        cases done
        exact .step (legitimate _ _ _) ⟨a,permitted,rfl⟩ (ih got)
      next => contradiction

theorem found {r : Dynamic.Rule} (valid : Plan r compact p xs out v) :
    ∃ acts, play p xs acts = some (out,v) := by
  induction valid with
  | finish _ closed =>
    change _ = [] at closed
    subst_vars
    exact ⟨[],by simp [play]⟩
  | @step p pad x xs rest v _ mode _ ih =>
    change ∃ a ∈ menu p, pad = pieces p a at mode
    obtain ⟨a,h,rfl⟩ := mode
    obtain ⟨acts,hit⟩ := ih
    refine ⟨a::acts,?_⟩
    rw [play,ite_eq_left h]
    simp only [jump,hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem lower (hit : play p xs acts = some (out,v)) : p ≤ v.finish := by
  rw [← (checked .complete hit).ending]
  exact move ..

theorem settle (p : Nat) : (halt (residue p)).score = metric p ⟨p,0,0⟩ := by
  simp only [halt,residue,metric,ceiling,Metric.mk.injEq,and_true]
  omega

theorem bill (p : Nat) (x : Chunk) (a : Action) (le : jump p x a ≤ v.finish) :
    (advance (prepare x) (residue p) a).fee.plus (metric (jump p x a) v) =
      metric p (v.pay (work x (endAt p (pieces p a))) (pieces p a).length) := by
  have growing : p ≤ jump p x a := Nat.le_trans (move ..) (move ..)
  rw [(lift x p a).2]
  simp only [metric,Bill.pay,Metric.plus,ceiling,Metric.mk.injEq,and_true];omega

end RCompress.Deflate.Splice.Align
