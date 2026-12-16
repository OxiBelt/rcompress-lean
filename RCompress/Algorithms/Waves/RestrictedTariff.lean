import RCompress.Algorithms.Waves.DirectAssignments

namespace RCompress.LZ.Wave.Joint.Tariff
variable {σ τ : Type} (g : Tariff σ τ) (allow : Token → Bool)

def restrict : Tariff σ τ where
  initial := g.initial
  offers t s := if allow t then g.offers t s else []
  finish := g.finish

def Inside (allow : Token → Bool) (ts : List Token) := ∀ t ∈ ts, allow t

def within (allow : Token → Bool) (route : Domain) : Domain :=
  fun ts => route ts ∧ Inside allow ts

theorem codes {ts : List Token} {e : Encoding σ τ} :
    (g.restrict allow).Encodes ts e ↔ g.Encodes ts e ∧ Inside allow ts := by
  induction ts generalizing e with
  | nil =>
    rw [Tariff.nil,Tariff.nil,and_iff_left (show Inside allow [] by simp [Inside])]
    rfl
  | cons t ts ih =>
    rw [Tariff.cons,Tariff.cons,Inside,List.forall_mem_cons]
    constructor
    · rintro ⟨z,enc,o,member,rfl⟩
      obtain ⟨old,valid⟩ := ih.mp enc
      simp only [restrict] at member
      split at member
      next hit => exact ⟨⟨_,old,_,member,rfl⟩,hit,valid⟩
      next => contradiction
    · rintro ⟨⟨z,enc,o,member,rfl⟩,hit,rest⟩
      exact ⟨_,ih.mpr ⟨enc,rest⟩,_,by simpa [restrict,hit] using member,rfl⟩

variable {r : Domain} {w cap : Nat} {p : Price} {xs : List (Solution σ τ)}

theorem prices {ts : List Token} {n : Nat} :
    (g.restrict allow).Prices ts n ↔ g.Prices ts n ∧ Inside allow ts := by
  constructor
  · rintro ⟨z,yes,fee⟩
    obtain ⟨code,ok⟩ := (g.codes allow).mp yes
    exact ⟨⟨_,code,fee⟩,ok⟩
  · rintro ⟨⟨z,yes,fee⟩,ok⟩
    exact ⟨_,(g.codes allow).mpr ⟨yes,ok⟩,fee⟩

theorem price_domain :
    Attained (g.restrict allow) r w cap p ↔ Attained g (within allow r) w cap p := by
  constructor
  · rintro ⟨ts,route,yes,plan⟩
    obtain ⟨old,ok⟩ := (g.prices allow).mp yes
    exact ⟨_,⟨route,ok⟩,old,plan⟩
  · rintro ⟨ts,⟨route,ok⟩,yes,plan⟩
    exact ⟨_,route,(g.prices allow).mpr ⟨yes,ok⟩,plan⟩

theorem carry (ok : Answer (g.restrict allow) r w cap xs) :
    Answer g (within allow r) w cap xs := by
  refine ⟨?_,fun q hit => ok.covers q ((g.price_domain allow).mpr hit),ok.distinct⟩
  intro x seen
  have ⟨route,enc,close,run⟩ := ok.valid x seen
  obtain ⟨old,valid⟩ := (g.codes allow).mp enc
  exact ⟨⟨route,valid⟩,old,close,run⟩

end RCompress.LZ.Wave.Joint.Tariff
