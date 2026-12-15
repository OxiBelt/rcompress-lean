import RCompress.Algorithms.Waves.TransferEquivalence
import RCompress.Algorithms.Waves.FixedTariff

namespace RCompress.LZ.Wave.Joint
open Direct

variable {σ τ : Type}

/-- Coding simulation requires agreement on the previous state,
    but can emit a different tag and a smaller bit charge. -/
def Simulates (g : Tariff σ τ) (t u : Token) :=
  ∀ s o, o ∈ g.offers u s → ∃ r ∈ g.offers t s,
    r.prior = o.prior ∧ r.charge ≤ o.charge

structure Replaces (g : Tariff σ τ) (w cap : Nat) (t u : Token) : Prop where
  size : t.size = u.size
  code : Simulates g t u
  schedule : ∀ z, Back.Good w z →
    Back.Better (Back.token w cap t z) (Back.token w cap u z)

variable {g : Tariff σ τ} {w cap : Nat} {t u v : Token}

theorem Replaces.refl (g : Tariff σ τ) (w cap : Nat) (t : Token) : Replaces g w cap t t :=
  ⟨rfl,fun _ o mem => ⟨o,mem,rfl,Nat.le_refl _⟩,fun _ _ => Back.Better.refl _⟩

theorem Replaces.trans (x : Replaces g w cap t u) (y : Replaces g w cap u v) :
    Replaces g w cap t v := by
  refine ⟨x.size.trans y.size,?_,fun z ok => (x.schedule z ok).trans (y.schedule z ok)⟩
  intro s o live
  obtain ⟨a,yes,eq,low⟩ := y.code _ _ live
  obtain ⟨b,hit,same,less⟩ := x.code _ _ yes
  exact ⟨_,hit,same.trans eq,Nat.le_trans less low⟩

theorem Replaces.extend (ok : Replaces g w cap t u)
    {x : Row σ τ} {o : Offer σ τ} (good : Back.Good w x.back)
    (hit : o ∈ g.offers u x.code.state) :
    ∃ p ∈ g.offers t x.code.state,
      Row.le (Row.prepend w cap t x p) (Row.prepend w cap u x o) := by
  obtain ⟨r,mem,state,price⟩ := ok.code _ _ hit
  exact ⟨r,mem,state,Nat.add_le_add_right price _,ok.schedule _ good⟩

theorem additive (f : Bellman.Price) (extra : Nat) :
    Simulates (Flat.tariff f extra) t u ↔ f t ≤ f u := by
  constructor
  · intro ok
    obtain ⟨o,hit,_,le⟩ := ok () ⟨(),(),f u⟩ (List.mem_singleton.mpr rfl)
    obtain rfl := List.mem_singleton.mp hit
    exact le
  · intro le s o hit
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,List.mem_singleton.mpr rfl,rfl,le⟩

theorem match_iff {d e n : Nat} (wide : 0 < w) (live : 0 < n)
    (one : 0 < d) (two : 0 < e) :
    Replaces g w cap (.copy d n) (.copy e n) ↔
      Simulates g (.copy d n) (.copy e n) ∧ Shape.check w cap n d e := by
  rw [Shape.exact wide live one two,Shape.strongest wide one two]
  exact ⟨fun h => ⟨h.code,h.schedule⟩,fun ⟨a,b⟩ => ⟨rfl,a,b⟩⟩

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint

def sim {σ τ : Type} [DecidableEq σ] (g : Tariff σ τ)
    (states : List σ) (t u : Token) :=
  states.all fun s => (g.offers u s).all fun o =>
    (g.offers t s).any fun r => decide (r.prior = o.prior ∧ r.charge ≤ o.charge)

theorem sim_iff {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ}
    {states : List σ} {t u : Token} (all : ∀ s, s ∈ states) :
    sim g states t u ↔ Simulates g t u := by
  simp only [sim,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun h s => h s (all s),fun h s _ => h s⟩

end RCompress.LZ.Wave.Joint
