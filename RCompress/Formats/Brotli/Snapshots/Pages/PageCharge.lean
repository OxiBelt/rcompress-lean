import RCompress.Formats.Brotli.Snapshots.Pages.FieldDirectory

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

def fill (xs : List Nat) := 8*charge xs - Narrow.width xs*xs.length

def gain (global : Nat) (xs : List Nat) := (global - Narrow.width xs)*xs.length

def saved (p : Nat) (xs : List Nat) :=
  ((splitRows p xs).map (gain (Narrow.width xs))).sum

def fillTotal (p : Nat) (xs : List Nat) :=
  ((splitRows p xs).map fill).sum

theorem alignment (xs : List Nat) :
    fill xs ≤ 7 ∧ 8*charge xs = Narrow.width xs*xs.length+fill xs := by
  unfold fill charge
  omega

theorem subtotal {w : Nat} {ps : List (List Nat)} (bounded : ∀ x ∈ ps, Narrow.width x ≤ w) :
    8*(ps.map charge).sum + (ps.map (gain w)).sum =
      w * (ps.map List.length).sum + (ps.map fill).sum := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have localWidth := bounded x List.mem_cons_self
    have tail := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have g : gain w x + Narrow.width x*x.length = w*x.length := by
      rw [gain,←Nat.add_mul,Nat.sub_add_cancel localWidth]
    have align := (alignment x).2
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem balance {p : Nat} (pos : 0 < p) (xs : List Nat) :
    8*price p xs + saved p xs + fill xs =
    8*charge xs + 24*amount p xs.length + fillTotal p xs := by
  have h (ys) (mem : ys ∈ splitRows p xs) : Narrow.width ys ≤ Narrow.width xs :=
    Narrow.minimum.mpr fun _ hit => Narrow.fits (inherited pos mem hit)
  have eq := subtotal h
  rw [volume pos] at eq
  have a := (alignment xs).2
  unfold price saved fillTotal
  omega

theorem improves {p : Nat} (pos : 0 < p) (xs : List Nat) :
    price p xs < charge xs ↔
      24*amount p xs.length + fillTotal p xs < saved p xs + fill xs := by
  have := balance pos xs
  omega

end RCompress.Brotli.Snapshots.Page
