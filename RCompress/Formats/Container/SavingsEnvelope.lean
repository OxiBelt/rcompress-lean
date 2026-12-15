import RCompress.Formats.Container.SparsePeak

namespace RCompress.Container.Stream.Pressure

structure Gain where
  field : Nat
  body : Nat
  deriving BEq, Repr, DecidableEq

def Gain.le (a b : Gain) : Prop := a.field ≤ b.field ∧ a.body ≤ b.body
def Gain.total (a : Gain) := a.field+a.body

def measured (p : Policy) (s : Brotli.Standard) (k cap : Nat) (xs : Bytes) : Gain :=
  let equal := charged false p s k cap xs
  ⟨old p s k cap xs-equal,equal-cost p s k cap xs⟩

/-- Independent attainability. Credit and packetization can vary. -/
def Attained (p : Policy) (s : Brotli.Standard) (cap : Nat) (g : Gain) :=
  ∃ k parts out, Extraction.decode p s k cap parts = some out ∧ measured p s k cap parts.flatten = g

def Greatest (p : Policy) (s : Brotli.Standard) (cap : Nat) (g : Gain) :=
  Attained p s cap g ∧ ∀ h, Attained p s cap h → h.le g

def effectiveCap (cap : Nat) := min cap full

def target (n : Nat) : Gain := ⟨9,if n < 8 then n-3 else n-1⟩

def maximum (cap : Nat) : Option Gain :=
  if cap < 3 then none else some (target (effectiveCap cap))

def exampleBytes (p : Profile) (cap : Nat) : Bytes :=
  let n := effectiveCap cap
  if n < 8 then Small.wire p.convention n else Fill.wire p.convention n

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat}
    {parts : List Bytes} {out : Archive × Nat} {g : Gain}

theorem upper (ok : Extraction.decode p s k cap parts = some out) :
    3 ≤ cap ∧ (measured p s k cap parts.flatten).le (target (effectiveCap cap)) ∧
      (measured p s k cap parts.flatten).total =
        old p s k cap parts.flatten - cost p s k cap parts.flatten := by
  have scale := holds ok
  unfold Scale at scale
  rcases out with ⟨a,j⟩
  obtain ⟨f,_,file,allowed,_⟩ := Extraction.accepted.mp ok
  have h := Small.feasible file allowed
  simp only [measured,Gain.le,Gain.total,target]
  by_cases small : effectiveCap cap < 8
  · rw [ite_eq_left small]
    unfold effectiveCap at *
    have capTiny : cap < 8 := by unfold full at small;omega
    have top := Small.limit file allowed capTiny
    obtain ⟨f',parse,_,eq⟩ := all ok
    rw [Frame.parse_iff.mpr file.1] at parse
    cases parse
    rw [← eq,← eq,observed,observed] at top
    unfold full at *
    omega
  · rw [ite_eq_right small];unfold effectiveCap at *;omega

theorem fit (low : 3 ≤ cap) :
    3 ≤ effectiveCap cap ∧ effectiveCap cap < 2^63 ∧ effectiveCap cap ≤ cap := by
  unfold effectiveCap full
  omega

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure

variable (p : Policy) (s : Brotli.Standard) {cap : Nat} {parts : List Bytes}

theorem tight (low : 3 ≤ cap) (same : parts.flatten = exampleBytes p.profile cap) :
    (∃ a, Extraction.decode p s 0 cap parts = some (a,0)) ∧
    measured p s 0 cap parts.flatten = target (effectiveCap cap) := by
  obtain ⟨lo,hi,enough⟩ := fit low
  rw [exampleBytes] at same
  split at same
  next small =>
    obtain ⟨a,ok⟩ := Small.admitted p s lo hi enough same
    obtain ⟨_,parse,_,agree⟩ := all ok
    rw [same,Frame.parse_iff.mpr (Small.valid p.profile hi).1] at parse
    cases parse
    have ⟨c,b,x⟩ := Small.prices p.profile lo
    rw [← agree] at c b x
    simp only [observed] at c b x
    refine ⟨⟨a,ok⟩,?_⟩
    rw [measured,c,b,x,target,ite_eq_left small]
    congr 1 <;> omega
  next large =>
    have bound : 8 ≤ effectiveCap cap := by omega
    obtain ⟨a,ok,_⟩ := Fill.accepted p s bound hi enough same
    obtain ⟨c,b,x⟩ := Fill.actual bound hi p s enough same
    refine ⟨⟨a,ok⟩,?_⟩
    rw [measured,c,b,x,target,ite_eq_right large]
    congr 1 <;> omega

theorem attained (low : 3 ≤ cap) : Attained p s cap (target (effectiveCap cap)) := by
  let xs := exampleBytes p.profile cap
  obtain ⟨⟨a,h⟩,eq⟩ := tight p s (parts := [xs]) low (by simp [xs])
  exact ⟨_,_,_,h,eq⟩

theorem Gain.antisymm {a b : Gain} (l : a.le b) (r : b.le a) : a = b := by
  cases a;cases b
  simp only [Gain.le] at *
  congr 1 <;> omega

theorem maximum_iff (cap : Nat) (g : Gain) : maximum cap = some g ↔ Greatest p s cap g := by
  constructor
  · intro hit
    rw [maximum] at hit
    split at hit
    · contradiction
    next low =>
      cases hit
      refine ⟨attained p s (by omega),?_⟩
      rintro _ ⟨_,_,_,ok,rfl⟩
      exact (upper ok).2.1
  · rintro ⟨⟨_,_,_,ok,rfl⟩,best⟩
    have ⟨low,one,_⟩ := upper ok
    have two := best _ (attained p s low)
    rw [maximum,ite_eq_right (by omega : ¬ cap < 3)]
    exact congrArg some (Gain.antisymm two one)

theorem impossible (cap : Nat) :
    maximum cap = none ↔ ¬ ∃ g, Attained p s cap g := by
  rw [maximum]
  by_cases h : cap < 3
  · rw [ite_eq_left h]
    refine ⟨fun _ => ?_,fun _ => rfl⟩
    rintro ⟨_,_,_,_,ok,_⟩
    have := (upper ok).1
    omega
  · rw [ite_eq_right h]
    exact ⟨by intro e;contradiction,fun no => (no ⟨_,attained p s (by omega)⟩).elim⟩

end RCompress.Container.Stream.Pressure
