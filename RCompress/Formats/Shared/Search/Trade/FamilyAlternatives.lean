import RCompress.Formats.Shared.Search.Trade.LocalPolicies

namespace RCompress.Shared.Search.Trade
open Brotli Share

def paid (t : Rate) : Space := .leaf ⟨t.opening,[]⟩

def family (t : Rate) (js : List Job) :=
  Space.either (rows t false js) (.series (paid t) (rows t true js))

theorem closed {sel : Selection} {js : List Job} :
    Legal false sel js ↔ ¬active sel js := by
  rw [uses]
  simp [Legal]

theorem modelFamily (t : Rate) (js : List Job) :
    Models (family t js) js (familyCost t js) := by
  constructor
  · intro sel
    by_cases enabled : active sel js
    · obtain ⟨p,h,eq⟩ := attainable t
        (show Legal true sel js from fun j _ => .inl rfl)
      refine ⟨(Point.mk t.opening []).join p,.inr ⟨_,p,rfl,h,rfl⟩,?_⟩
      simp only [Point.join,eq,familyCost,enabled,↓reduceIte]
    · obtain ⟨p,h,eq⟩ := attainable t (closed.mpr enabled)
      exact ⟨p,.inl h,by simp [familyCost,enabled,eq]⟩
  · rintro p (off|⟨a,b,left,right,rfl⟩)
    · exact (describes off).1
    · change a = ⟨t.opening,[]⟩ at left
      subst a
      exact (describes right).1
  · rintro p (off|⟨a,b,left,right,rfl⟩) sel h
    · obtain ⟨free,cost⟩ := (describes off).2 sel h
      rw [familyCost,ite_eq_right (closed.mp free),Bill.left,cost]
      exact Bill.Fits.refl _
    · change a = ⟨t.opening,[]⟩ at left
      subst a
      have cost := ((describes right).2 sel (compatible.mp h).2).2
      simp only [familyCost,Point.join,cost]
      split
      · exact Bill.Fits.refl _
      · exact (Bill.free _).add (Bill.Fits.refl _)

theorem unclaimed (t : Rate) (js : List Job) (sel : Selection) (no : ¬active sel js) :
    (familyCost t js sel).Fits (t.opening.add (variableCost t sel js)) := by
  rw [familyCost,ite_eq_right no]
  exact (Bill.free _).add (Bill.Fits.refl _)

end RCompress.Shared.Search.Trade
