import RCompress.Formats.Zstd.Reverse.ChoiceMachine
import RCompress.Formats.Zstd.Reverse.DemandDistinct
import RCompress.Algorithms.Waves.DirectLabels

namespace RCompress.Zstd.Backward.Search
open LZ Wave Wave.Joint

abbrev Ledger := Encoding State Nat

def codes : Token → List Nat
  | .lit _ => [0]
  | .copy d _ => [1,2,3,d+3]

def option (u : Bool) (s : State) (t : Token) (v : Nat) : Offer State Nat :=
  let p := applyTag u s (t,v)
  ⟨p.1,v,p.2⟩

def offers (u : Bool) (s : State) (t : Token) :=
  ((codes t).map (option u s t)).filter (fun o => o.prior.need.isSome)

def tariff (u : Bool) (n : Nat) (r : Repeats) : Tariff State Nat where
  initial := place u n []
  offers t s := Search.offers u s t
  finish s := if (expand s.need).Holds 0 r then some (finish s) else none

variable {u : Bool} {s : State} {t : Token} {v l n : Nat} {r : Repeats} {o : Offer State Nat}

theorem admitted : o ∈ (tariff u n r).offers t s ↔
    o.tag ∈ codes t ∧ o = option u s t o.tag ∧ o.prior.need.isSome := by
  change o ∈ Search.offers u s t ↔ _
  rw [offers,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨w,hit,rfl⟩,live⟩
    exact ⟨hit,rfl,live⟩
  · rintro ⟨tag,eq,live⟩
    exact ⟨⟨_,tag,eq.symm⟩,live⟩

theorem bound (u : Bool) (s : State) (t : Token) : (offers u s t).length ≤ 4 := by
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_map]
  cases t <;> simp [codes]

theorem enough (live : (expand (advance t v s.need)).Holds l r) (u : Bool) (n : Nat)
    (start : Repeats) : option u s t v ∈ (tariff u n start).offers t s := by
  have available := (possible (q := advance t v s.need)).mpr ⟨l,r,live⟩
  rw [advances] at live
  refine admitted.mpr ⟨?_,rfl,available⟩
  change v ∈ codes t
  cases t with
  | lit b => exact List.mem_singleton.mpr (Boundary.literal.mp live).1
  | copy d k =>
    obtain ⟨z,step,hit,_⟩ := Boundary.copy.mp live
    have := step.values
    simp [codes];omega

theorem closure {z : Ledger} {b : Nat} :
    (tariff u n r).close z = some b ↔
    (expand z.state.need).Holds 0 r ∧ z.bits + finish z.state = b := by
  simp only [Tariff.close,tariff]
  split <;> simp [*]

end RCompress.Zstd.Backward.Search
