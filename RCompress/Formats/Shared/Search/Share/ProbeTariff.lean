import RCompress.Formats.Shared.Search.Share.CrossFamily

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

/-- Event weights are deliberately separate. The unit instance
    compares three normalized loop counts with setup charges. -/
structure Weights where
  pair : Nat := 1
  mask : Nat := 1
  request : Nat := 1
  postWrite : Nat := 1
  wordWrite : Nat := 1
  deriving DecidableEq, Repr

def pass (n : Nat) (c : Class) (out : Bytes) :=
  decide (Length.route c out.length = .exact n) && (peel c.lead c.trail out).isSome

def demand (n : Nat) (targets : List Bytes) (j : Job) :=
  (targets.filter (pass n j.shape)).length

def charge (u : Weights) (w t q : Nat) : Path → Nat
  | .scan => u.pair*(w*t*q)
  | .post => u.postWrite*(4*t) + u.mask*(w*q)
  | .project => u.request*(t*q)

def prices (u : Weights) (w n : Nat) (targets : List Bytes) : Prices := fun _ =>
  ⟨u.wordWrite*w,fun j => charge u w j.rows.length (demand n targets j)⟩

def trained (u : Weights) (targets : List Bytes) : Strategy := fun b n js =>
  schedule (prices u b.size n targets) js

theorem noWork (u : Weights) (w t : Nat) :
    charge u w t 0 .scan = 0 ∧ charge u w t 0 .project = 0 := by simp [charge]

theorem inactive {n : Nat} {targets : List Bytes} {j : Job} (u : Weights) (b : Bank)
    (js : List Job) (cold : demand n targets j = 0) :
    trained u targets b n js j = .scan := by
  simp only [trained,schedule]
  split <;> simp [Tariff.enabled,Tariff.closed,Tariff.localFee,prices,cold,charge]

theorem constant {n : Nat} {j : Job} (zero : j.shape.family.extent n = 0)
    (targets : List Bytes) : demand n targets j = 0 := by
  simp [demand,pass,Length.exactLength,zero]

theorem gate (n : Nat) (j : Job) (out : Bytes) :
    pass n j.shape out ↔ 0 < j.shape.family.extent n ∧
      ∃ core, out = j.shape.lead ++ core ++ j.shape.trail ∧
        core.length = j.shape.family.extent n := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,Length.exactLength,
    Option.isSome_iff_exists,peel_iff]
  constructor
  · rintro ⟨⟨size,pos⟩,core,rfl⟩
    simp only [Class.extent,List.length_append] at size
    exact ⟨pos,core,rfl,by omega⟩
  · rintro ⟨pos,core,rfl,len⟩
    exact ⟨⟨by simp [Class.extent,len,Nat.add_assoc],pos⟩,core,rfl⟩

theorem trainedBest (u : Weights) (targets : List Bytes) (b : Bank) (n : Nat)
    (js : List Job) (sel : Selection) :
    quote (prices u b.size n targets) js (trained u targets b n js) ≤
      quote (prices u b.size n targets) js sel := minimum ..

end Pricing

end RCompress.Shared.Search.Share
