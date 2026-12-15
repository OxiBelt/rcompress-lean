import RCompress.Cost.TariffCut

namespace RCompress.Deflate.Describe.Number

/-- Long-only first on ties. Disabled or impossible code 18
    reduces to a single fixed-count problem. -/
def menu (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  if Range p w n then
    if skip p n then [pureLong n] else pureLong n :: proposals p w seed n (n/138)
  else proposals p w seed n 0

def solve (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  (menu p w seed n).minOn? (bill p w)

variable {p : Prices} {w n : Nat} {seed : Bool} {c : Counts}

theorem valid (mem : c ∈ menu p w seed n) : Legal p w seed n c := by
  rw [menu] at mem
  split at mem
  next live =>
    split at mem
    · rw [List.mem_singleton.mp mem];exact pure_valid live _
    · rcases List.mem_cons.mp mem with rfl|old
      · exact pure_valid live _
      · exact (proposal old).1
  next => exact (proposal mem).1

theorem dominates (cheap : p 18 ≤ 7) (ok : Legal p w seed n c) :
    ∃ v ∈ menu p w seed n, bill p w v ≤ bill p w c := by
  rw [menu]
  split
  next live =>
    split
    next done =>
      exact ⟨_,List.mem_cons_self,closed cheap live ok done⟩
    next =>
      rcases bracket ok cheap with same|pay
      · obtain ⟨v,mem,le⟩ := covers_at ok
        rw [same] at mem
        exact ⟨v,List.mem_cons_of_mem _ mem,le⟩
      · exact ⟨_,List.mem_cons_self,pay⟩
  next blocked =>
    have le := covers_at ok
    rwa [disabled ok blocked] at le

theorem sound (got : solve p w seed n = some c) : Legal p w seed n c :=
  valid (List.minOn?_mem got)

theorem minimum (cheap : p 18 ≤ 7) (ok : Legal p w seed n c) :
    ∃ v, solve p w seed n = some v ∧ bill p w v ≤ bill p w c := by
  obtain ⟨_,mem,le⟩ := dominates cheap ok
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
    Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

theorem unavailable (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (cheap : p 18 ≤ 7) :
    solve p w seed n = none ↔ ¬ ∃ c, Legal p w seed n c := by
  constructor
  · rintro miss ⟨c,ok⟩
    obtain ⟨_,yes,_⟩ := minimum cheap ok
    rw [miss] at yes;contradiction
  · intro no
    cases hit : solve p w seed n with
    | none => rfl
    | some v => exact False.elim (no ⟨_,sound hit⟩)

end RCompress.Deflate.Describe.Number
