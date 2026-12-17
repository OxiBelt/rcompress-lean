import RCompress.Formats.Brotli.Snapshots.Pages.CombinedEndpoints
import RCompress.Formats.Brotli.Snapshots.Pages.PageMenu

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

open Palette

def units : List Nat := [1,2,4,8,16,32,64,128]

def prices (vs base : List UInt64) (us : List Nat) (o : Order) :=
  let xs := ranks (rearrange vs base o) vs
  (0::us).map fun u => Offer.mk o u (Ends.quote u xs)

def choices (vs base : List UInt64) (us : List Nat) := menu.flatMap (prices vs base us)

def winner (vs base : List UInt64) (us : List Nat) :=
  (choices vs base us).minOn Offer.bytes (by simp [choices,menu,prices])

def outcome (vs base : List UInt64) (us : List Nat) :=
  let w := winner vs base us
  table w.size (rearrange vs base w.order) vs

theorem readback {vs base : List UInt64} (ok : Represents base vs) (us : List Nat) (i : Nat) :
    (outcome vs base us).lookup i = vs[i]? :=
  recovered (legal ok _) _ _

theorem winning (vs base : List UInt64) (us : List Nat) :
    (outcome vs base us).bytes = (winner vs base us).bytes+Page.charge (base.map UInt64.toNat) := by
  have hit : winner vs base us ∈ choices vs base us := List.minOn_mem
  obtain ⟨o,_,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,_,eq⟩ := List.mem_map.mp mem
  dsimp only [outcome]
  rw [←eq,stored,maskCharge (reorders ..)]

theorem minimum (vs base : List UInt64) (us : List Nat) (o : Order) {u : Nat}
    (h : u ∈ 0::us) :
    (outcome vs base us).bytes ≤ (table u (rearrange vs base o) vs).bytes := by
  have all : o ∈ menu := by cases o <;> simp [menu]
  have mem : Offer.mk o u (Ends.quote u (ranks (rearrange vs base o) vs)) ∈
      choices vs base us :=
    List.mem_flatMap.mpr ⟨o,all,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  rw [winning,stored,maskCharge (reorders ..)]
  exact Nat.add_le_add_right (List.apply_minOn_le_of_mem (f := Offer.bytes) mem) _

theorem refines {xs : List Nat} (few : ∀ x ∈ xs, x < 16) (short : xs.length ≤ 32768) (u : Nat) :
    Ends.quote u xs ≤ Page.fee (8*u) xs := by
  by_cases zero : u = 0
  · simp [Ends.quote,Page.fee,zero]
  · have h := (Ends.bounded (Nat.pos_of_ne_zero zero) few short).2
    simp only [Ends.quote,Page.fee,ite_eq_right zero,ite_eq_right (by omega : 8*u ≠ 0)]
    omega

theorem neverMore {vs base : List UInt64} (ok : Represents base vs) (few : base.length ≤ 16)
    (short : vs.length ≤ 32768) (us : List Nat) {row : Packed}
    (actual : Page.selected vs base (us.map (8*·)) = some row) :
    (outcome vs base us).bytes ≤ row.bytes := by
  let offer := choose vs base (us.map (8*·))
  obtain ⟨inside,eq,_⟩ := optimal vs base (us.map (8*·))
  obtain ⟨u,mem,len⟩ : ∃ u ∈ 0::us, 8*u = offer.size := by
    rcases inside with zero|present
    · exact ⟨0,List.mem_cons_self,zero.symm⟩
    · obtain ⟨u,h,e⟩ := List.mem_map.mp present
      exact ⟨u,List.mem_cons_of_mem _ h,e⟩
  apply Nat.le_trans (minimum vs base us offer.order mem)
  have small : ∀ x ∈ ranks (rearrange vs base offer.order) vs, x < 16 := by
    intro x h
    have lt := live (legal ok offer.order) h
    rw [(reorders ..).length_eq] at lt;omega
  have span : (ranks (rearrange vs base offer.order) vs).length ≤ 32768 := by simpa [ranks]
  rw [stored,maskCharge (reorders ..),Page.total actual,eq,Page.quote,←len]
  exact Nat.add_le_add_right (refines small span u) _

end Ends

end RCompress.Brotli.Snapshots.Page
