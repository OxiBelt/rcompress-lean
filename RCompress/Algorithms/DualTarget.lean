import RCompress.Cost.DualInterval

namespace RCompress.Brotli.Run.Dual

def visit (c : Curve) (target p : Nat) (r : Region) (later : Region → Peak) :=
  let line := tangent p c
  let here := sample p line
  if target ≤ here.score then here
  else match r.follow line target with
    | none => here
    | some next => prefer here (later next)

def probe (c : Curve) (target : Nat) : Nat → Region → Peak
  | 0,r => sample r.middle (tangent r.middle c)
  | k+1,r => visit c target r.middle r (probe c target k)

structure Reaches (c : Curve) (target : Nat) (r : Region) (x : Peak) (limit : Nat) : Prop where
  valid : Valid c x
  cover : ∀ j, r.has j → target ≤ gain c j → target ≤ x.score
  work : x.probes ≤ limit

variable {c : Curve} {target p k : Nat} {r : Region} {later : Region → Peak}

theorem keep (ih : ∀ next, gain c p < target →
    r.follow (tangent p c) target = some next → Reaches c target next (later next) k) :
    Reaches c target r (visit c target p r later) (k+1) := by
  have exact := sample_ok p c
  simp only [visit]
  split
  next yes => exact ⟨exact,fun _ _ _ => yes,Nat.zero_lt_succ _⟩
  next missed =>
    have eq : (sample p (tangent p c)).score = gain c p := exact
    have bad : gain c p < target := by omega
    split
    next endAt =>
      refine ⟨exact,?_,Nat.zero_lt_succ _⟩
      intro j pos hit
      obtain ⟨_,found,_⟩ := contains bad j pos hit
      rw [endAt] at found;contradiction
    next next more =>
      have recursed := ih next bad more
      obtain ⟨valid,score,cost⟩ := choose_ok exact recursed.valid
      refine ⟨valid,?_,?_⟩
      · intro j pos hit
        obtain ⟨child,found,inside⟩ := contains bad j pos hit
        rw [more] at found
        cases found
        have := recursed.cover j inside hit
        omega
      · rw [cost,show (sample p (tangent p c)).probes = 1 by rfl]
        have := recursed.work
        omega

theorem sufficient (c : Curve) (target : Nat) (lo : r.ok) (cap : r.width < 2^(k+1)) :
    Reaches c target r (probe c target k r) (k+1) := by
  induction k generalizing r with
  | zero =>
    have ok := sample_ok r.middle c
    refine ⟨ok,?_,Nat.le_refl _⟩
    intro j inside yes
    have eq : j = r.middle := by
      unfold Region.has at inside
      unfold Region.width at cap
      unfold Region.middle
      omega
    subst j
    exact Nat.le_trans yes (Nat.le_of_eq ok.symm)
  | succ k ih =>
    rw [probe]
    apply keep
    intro next miss step
    obtain ⟨valid,bound⟩ := halves miss step
    rw [Nat.pow_succ] at cap
    exact ih valid (by omega)

def focus (bs : List Piece) (target : Nat) :=
  let c := model bs
  let h := top c
  let steps := (h+1).log2
  let r : Region := ⟨0,h⟩
  visit c target (min (seed bs) h) r (probe c target steps)

theorem focused (bs : List Piece) (target : Nat) :
    let c := model bs
    let out := focus bs target
    Valid c out ∧ out.probes ≤ (top c+1).log2+2 ∧ (target ≤ out.score ↔ target ≤ (peak bs).score) := by
  let c := model bs
  let h := top c
  let p := min (seed bs) h
  let r : Region := ⟨0,h⟩
  have result : Reaches c target r (focus bs target) ((h+1).log2+1+1) := by
    unfold focus
    apply keep
    intro next failed hit
    obtain ⟨ok,limits⟩ := smaller failed hit
    apply sufficient _ _ ok
    have included : next.width ≤ h+1 := by
      unfold Region.width
      change (min (seed bs) h < next.lo ∧ next.hi = h) ∨
        (next.lo = 0 ∧ next.hi < min (seed bs) h) at limits
      omega
    exact Nat.lt_of_le_of_lt included Nat.lt_log2_self
  obtain ⟨valid,best,_⟩ := optimum bs
  refine ⟨result.valid,result.work,?_,?_⟩
  · intro hit
    exact Nat.le_trans hit (Nat.le_trans (Nat.le_of_eq result.valid) (best _))
  · intro high
    have bound : (peak bs).price ≤ h := by
      have limits := (exact_search c 0 h).domain
      exact Nat.le_trans limits.2 (by simp)
    exact result.cover (peak bs).price ⟨Nat.zero_le _,bound⟩ (Nat.le_trans high (Nat.le_of_eq valid))

end RCompress.Brotli.Run.Dual
