import RCompress.Formats.Brotli.Snapshots.Pages.PermutedBook

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow Palette

structure Offer where
  order : Order
  size : Nat
  bytes : Nat
  deriving Repr,BEq,DecidableEq

/-- Size zero denotes the unpaged encoding. -/
def fee (p : Nat) (xs : List Nat) :=
  if p = 0 then Page.charge xs else Page.price p xs

def rates (vs base : List UInt64) (periods : List Nat) (o : Order) :=
  let xs := ranks (rearrange vs base o) vs
  (0::periods).map fun p => Offer.mk o p (fee p xs)

def offers (vs base : List UInt64) (periods : List Nat) :=
  menu.flatMap (rates vs base periods)

def choose (vs base : List UInt64) (periods : List Nat) :=
  (offers vs base periods).minOn Offer.bytes (by simp [offers,menu,rates])

def quote (vs base : List UInt64) (o : Order) (p : Nat) :=
  fee p (ranks (rearrange vs base o) vs)

theorem member (vs base : List UInt64) (periods : List Nat) (a : Offer) :
    a ∈ offers vs base periods ↔
      (a.size = 0 ∨ a.size ∈ periods) ∧ a.bytes = quote vs base a.order a.size := by
  have all (o : Order) : o ∈ menu := by cases o <;> simp [menu]
  rw [offers,List.mem_flatMap]
  constructor
  · rintro ⟨o,_,hit⟩
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hit
    exact ⟨List.mem_cons.mp h,rfl⟩
  · rintro ⟨range,eq⟩
    exact ⟨a.order,all _,List.mem_map.mpr ⟨a.size,List.mem_cons.mpr range,
      by unfold quote at eq;rw [←eq]⟩⟩

theorem optimal (vs base : List UInt64) (periods : List Nat) :
    let best := choose vs base periods
    (best.size = 0 ∨ best.size ∈ periods) ∧
    best.bytes = quote vs base best.order best.size ∧
    ∀ o p, p = 0 ∨ p ∈ periods → best.bytes ≤ quote vs base o p := by
  have h : choose vs base periods ∈ offers vs base periods := List.minOn_mem
  obtain ⟨mem,eq⟩ := (member ..).mp h
  refine ⟨mem,eq,?_⟩
  intro o p valid
  have present : Offer.mk o p (quote vs base o p) ∈ offers vs base periods :=
    (member ..).mpr ⟨valid,rfl⟩
  exact List.apply_minOn_le_of_mem (f := Offer.bytes) present

theorem countOffers (vs base : List UInt64) (periods : List Nat) :
    (offers vs base periods).length = 3*(1+periods.length) := by
  simp [offers,menu,rates]
  omega

end RCompress.Brotli.Snapshots.Page
