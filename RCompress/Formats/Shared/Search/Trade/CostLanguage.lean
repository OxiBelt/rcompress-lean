import RCompress.Formats.Shared.Search.Trade.PolicyExpression

namespace RCompress.Shared.Search.Trade
open Brotli Share

structure Rate where
  opening : Bill
  item : Job → Path → Bill

abbrev Tariffs := Family → Rate

def variableCost (t : Rate) (sel : Selection) : List Job → Bill
  | [] => .zero
  | j::js => (t.item j (sel j)).add (variableCost t sel js)

def familyCost (t : Rate) (js : List Job) (sel : Selection) :=
  let fixed := if Share.active sel js then t.opening else .zero
  fixed.add (variableCost t sel js)

def totalCost (ts : Tariffs) (js : List Job) (sel : Selection) : List Family → Bill
  | [] => .zero
  | f::fs => (familyCost (ts f) (members js f) sel).add (totalCost ts js sel fs)

def measure (ts : Tariffs) (js : List Job) (sel : Selection) :=
  totalCost ts js sel (families js)

def Valid (ts : Tariffs) (js : List Job) (c : Bill) :=
  ∃ sel, measure ts js sel = c

def Compatible (p : Point) (sel : Selection) := ∀ j a, (j,a) ∈ p.route → sel j = a

theorem compatible {p q : Point} {sel : Selection} :
    Compatible (p.join q) sel ↔ Compatible p sel ∧ Compatible q sel := by
  constructor
  · intro h
    exact ⟨fun j a m => h j a (List.mem_append_left _ m),
      fun j a m => h j a (List.mem_append_right _ m)⟩
  · rintro ⟨l,r⟩ j a mem
    exact (List.mem_append.mp mem).elim (l j a) (r j a)

/-- A speculative plan may pay for an unnecessary opening.
    Readback must be feasible at a weakly smaller actual charge. -/
structure Models (t : Space) (js : List Job) (real : Selection → Bill) : Prop where
  covers : ∀ sel, ∃ p, t.Has p ∧ p.bill = real sel
  order : ∀ p, t.Has p → p.route.map Prod.fst = js
  safe : ∀ p, t.Has p → ∀ sel, Compatible p sel → (real sel).Fits p.bill

def empty : Space := .leaf ⟨.zero,[]⟩

theorem nilModel : Models empty [] (fun _ => .zero) := by
  constructor
  · exact fun _ => ⟨_,rfl,rfl⟩
  · rintro p (h : p = _)
    subst p;rfl
  · rintro p (h : p = _) sel _
    subst p;exact Bill.Fits.refl _

theorem series {l r : Space} {xs ys : List Job} {a b : Selection → Bill}
    (left : Models l xs a) (right : Models r ys b) :
    Models (.series l r) (xs++ys) (fun sel => (a sel).add (b sel)) := by
  constructor
  · intro sel
    obtain ⟨x,hx,u⟩ := left.covers sel
    obtain ⟨y,hy,v⟩ := right.covers sel
    exact ⟨_,⟨x,y,hx,hy,rfl⟩,by simp only [Point.join,u,v]⟩
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    simp only [Point.join,List.map_append,left.order x hx,right.order y hy]
  · rintro _ ⟨x,y,hx,hy,rfl⟩ sel ok
    have h := compatible.mp ok
    exact (left.safe _ hx sel h.1).add (right.safe _ hy sel h.2)

end RCompress.Shared.Search.Trade
