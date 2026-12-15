import RCompress.Algorithms.Waves.MatchOrder

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} (g : Tariff σ τ)

/-- Decidable test for coding simulation. The implementation can
    be a price comparison or a verified state catalogue. -/
structure Test where
  compare : Token → Token → Bool
  correct : ∀ t u, compare t u ↔ Simulates g t u

namespace Test

def flat (f : Bellman.Price) (extra : Nat) : Test (Flat.tariff f extra) where
  compare t u := decide (f t ≤ f u)
  correct _ _ := by rw [decide_eq_true_eq,additive]

def finite [DecidableEq σ] (states : List σ) (full : ∀ s, s ∈ states) : Test g where
  compare := sim g states
  correct _ _ := sim_iff full

def proper : Token → Prop
  | .lit _ => False
  | .copy d n => 0 < d ∧ 0 < n

def Related (w cap : Nat) (t u : Token) :=
  t = u ∨ (0 < w ∧ proper t ∧ proper u ∧ Replaces g w cap t u)

variable {g : Tariff σ τ} (test : Test g)

def usable (w cap : Nat) (t u : Token) : Bool :=
  if t = u then true else
    match t,u with
    | .copy d n,.copy e m =>
      decide (0 < w ∧ 0 < d ∧ 0 < n ∧ 0 < e ∧ n = m) &&
        test.compare t u && Direct.Shape.check w cap n d e
    | _,_ => false

theorem usable_iff (w cap : Nat) (t u : Token) :
    test.usable w cap t u ↔ Related g w cap t u := by
  unfold usable Related
  by_cases diff : t = u
  · rw [ite_eq_left diff];exact iff_of_true rfl (.inl diff)
  · rw [ite_eq_right diff,or_iff_right diff]
    cases t <;> cases u <;> simp only [proper,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,false_and,and_false,iff_self]
    case copy.copy d n e m =>
      constructor
      · rintro ⟨⟨⟨wide,pos,long,valid,rfl⟩,yes⟩,live⟩
        exact ⟨wide,⟨pos,long⟩,⟨valid,long⟩,(match_iff wide long pos valid).mpr
          ⟨(test.correct _ _).mp yes,live⟩⟩
      · rintro ⟨wide,⟨pos,long⟩,⟨valid,_⟩,ok⟩
        have len : n = m := ok.size
        subst m
        have ⟨code,live⟩ := (match_iff wide long pos valid).mp ok
        exact ⟨⟨⟨wide,pos,long,valid,rfl⟩,(test.correct _ _).mpr code⟩,live⟩

end Test
end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint.Test

variable {σ τ : Type} {g : Tariff σ τ} {w cap : Nat} {t u v : Token}

theorem Related.replaces (ok : Related g w cap t u) : Replaces g w cap t u := by
  rcases ok with rfl|h
  · exact .refl ..
  · exact h.2.2.2

theorem Related.trans (a : Related g w cap t u) (b : Related g w cap u v) :
    Related g w cap t v := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  exact .inr ⟨a.1,a.2.1,b.2.2.1,a.2.2.2.trans b.2.2.2⟩

def order (test : Test g) (w cap : Nat) : Preference Token where
  le := Related g w cap
  dec := fun t u => decidable_of_iff _ (test.usable_iff w cap t u)
  refl _ := .inl rfl
  trans := Related.trans

end RCompress.LZ.Wave.Joint.Test

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} (g : Tariff σ τ)

structure Selector (a : Graph) (w cap : Nat) where
  edges : Nat → List Token
  allowed : ∀ i t, t ∈ edges i → a.Allowed i t ∧ fits cap t
  covers : ∀ i t, a.Allowed i t → fits cap t → ∃ u ∈ edges i, Replaces g w cap u t

variable {g : Tariff σ τ}

def admitted (a : Graph) (cap i : Nat) := (a.edges i).filter (fits cap)

theorem admitted_iff {a : Graph} {i cap : Nat} {t : Token} :
    t ∈ admitted a cap i ↔ a.Allowed i t ∧ fits cap t := by
  rw [admitted,List.mem_filter,Graph.edges_iff]

def Test.select (test : Test g) (a : Graph) (w cap : Nat) : Selector g a w cap where
  edges i := (test.order w cap).prune (admitted a cap i)
  allowed i t hit := admitted_iff.mp
    (((test.order w cap).basic (admitted a cap i)).valid t hit)
  covers i t live room := by
    obtain ⟨s,hit,le⟩ := ((test.order w cap).basic (admitted a cap i)).covers t
      (admitted_iff.mpr ⟨live,room⟩)
    exact ⟨_,hit,Test.Related.replaces le⟩

theorem Test.limit (test : Test g) (a : Graph) (w cap i : Nat) :
    ((test.select a w cap).edges i).length ≤ (admitted a cap i).length :=
  (test.order w cap).length _

end RCompress.LZ.Wave.Joint
