import RCompress.Algorithms.SlotTable
import RCompress.Algorithms.TailMenu

namespace RCompress.Brotli.Encode.Cache
open LZ

def count (v : Live) := (row v.allowed).selected.length

def menus (mode : Config) (v : Live) (part : Phrase) :=
  ((row v.allowed).selected.map (fun i => (options mode (view v.base i) part).length)).sum

def account (mode : Config) (v : Live) : List Phrase → Nat × Nat
  | [] => (0,0)
  | q::qs =>
    let rest := account mode (fast v q) qs
    (count v + rest.1,menus mode v q + rest.2)

theorem many {a : Type} (xs : List a) (f : a → Nat) {k : Nat} (ok : ∀ x, f x ≤ k) :
    (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul]
    have := ok x;omega

theorem charged {lim : Limits} {prior xs : Bytes} {ps : List Phrase}
    (path : Meaning lim prior ps xs) (v : Live) (mode : Config) :
    let pair := account mode v ps
    ps.length ≤ pair.1 ∧ pair.1 ≤ 8*ps.length ∧ pair.2 ≤ 6*pair.1 + 272 := by
  induction path generalizing v with
  | nil => exact ⟨Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  | @literals _ xs _ =>
    have bound : menus mode v (.tail xs) ≤ count v * 40 :=
      many _ _ (fun _ => forty xs)
    have size : 1 ≤ count v ∧ count v ≤ 8 := row_size v.allowed
    simp only [account,List.length_singleton]
    omega
  | @copy _ xs d n _ ps _ _ _ _ _ ih =>
    have bound : menus mode v (.back xs d n) ≤ count v * 6 :=
      many _ _ (fun _ => copy_size ..)
    have size : 1 ≤ count v ∧ count v ≤ 8 := row_size v.allowed
    have h := ih (fast v (.back xs d n))
    simp only [account,List.length_cons] at *
    omega

end RCompress.Brotli.Encode.Cache
