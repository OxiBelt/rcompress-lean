import RCompress.Formats.Brotli.Snapshots.FallbackFamily

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

/-- A frozen row exposes the byte charge and random access to its
    paired flags. The source bytes remain in the dictionary. -/
structure RowBank where
  payload : Nat
  load : Nat → Nat → Option Pair

def ValidRow (p : RowBank) (ws : List Bytes) :=
  (∀ i : Nat, ∀ xs, ws[i]? = some xs → xs.length ≤ 31 → p.load i xs.length = some (image xs)) ∧
  (∀ i : Nat, ws[i]? = none → ∀ n, p.load i n = none)

abbrev Builder := Nat → List Bytes → RowBank
def Verified (f : Builder) := ∀ n ws, ValidRow (f n ws) ws

@[noinline] def freeze (a : Storage) : RowBank := ⟨a.bytes,a.load⟩

def builder (m : Tile.Layout) (k : Nat) (choose : Nat → Form) : Builder :=
  fun n ws => freeze (prepare m k (choose n) ws)

theorem builds (m : Tile.Layout) (k : Nat) (choose : Nat → Form) :
    Verified (builder m k choose) := by
  intro n ws
  exact ⟨fun _ _ h small => present h small m k _,fun _ h _ => absent h m k _ _⟩

def batch (w : WordList) (cap n : Nat) :=
  (List.range (min cap (population w.depths n))).map (w.fetch n)

def indexed (f : Builder) (w : WordList) (cap : Nat) :=
  ((List.range 28).map fun j => f (j+4) (batch w cap (j+4))).toArray

def resolve (bank : Array RowBank) (n i len : Nat) : Option Pair :=
  if 4 ≤ n ∧ n ≤ 31 then bank[n-4]?.bind fun row => row.load i len
  else none

theorem rowAt (f : Builder) (w : WordList) (cap : Nat) {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 31) :
    (indexed f w cap)[n-4]? = some (f n (batch w cap n)) := by
  simp only [indexed,List.getElem?_toArray,List.getElem?_map,List.getElem?_range
    (by omega : n-4 < 28),Option.map_some,Nat.sub_add_cancel lo]

theorem fetchAt {f : Builder} (ok : Verified f) (w : WordList) (cap n i : Nat) :
    resolve (indexed f w cap) n i (w.fetch n i).length =
      if 4 ≤ n ∧ n ≤ 31 ∧ i < cap ∧ i < population w.depths n then
        some (image (w.fetch n i)) else none := by
  rw [resolve]
  by_cases range : 4 ≤ n ∧ n ≤ 31
  · rw [ite_eq_left range,rowAt _ _ _ range.1 range.2,Option.bind_some]
    by_cases h : i < min cap (population w.depths n)
    · rw [ite_eq_left (by omega : 4 ≤ n ∧ n ≤ 31 ∧ i < cap ∧ i < population w.depths n)]
      refine (ok _ _).1 _ _ ?_ ?_
      · simp [batch,List.getElem?_range h]
      · rw [WordList.slice,List.length_take];omega
    · rw [ite_eq_right (by omega : ¬(4 ≤ n ∧ n ≤ 31 ∧ i < cap ∧ i < population w.depths n))]
      apply (ok _ _).2
      apply List.getElem?_eq_none
      simpa [batch] using Nat.le_of_not_gt h
  · rw [ite_eq_right range,ite_eq_right (by omega :
      ¬(4 ≤ n ∧ n ≤ 31 ∧ i < cap ∧ i < population w.depths n))]

end Palette

end RCompress.Brotli.Snapshots
