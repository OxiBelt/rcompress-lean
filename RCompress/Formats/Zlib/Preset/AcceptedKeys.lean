import RCompress.Formats.Zlib.Preset.HistoryPlan

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def screen (t : Task) (w k : Nat) (js : List Nat) (a : Image) : Option Bytes :=
  if passes t w k (a.history w) then some (pull js a) else none

@[noinline] def summarize (t : Task) (w k : Nat) (xs : List Image) : Answer :=
  let js := positions t w
  Catalogue.solve (screen t w k js) xs

variable {t : Task} {w k : Nat} {a : Image} {xs : List Image} {z : Bytes}

theorem filter :
    screen t w k (positions t w) a = some z ↔
    (∃ y, t.Admits w k (a.history w) y) ∧ key t (a.history w) = z := by
  rw [screen]
  split
  next ok =>
    obtain ⟨y,h⟩ := accepted.mp ok
    rw [pullEq h,Option.some.injEq]
    exact ⟨fun eq => ⟨⟨y,h⟩,eq⟩,And.right⟩
  next no =>
    exact ⟨fun e => by contradiction,fun h => (no (accepted.mpr h.1)).elim⟩

theorem exactKeys (t : Task) (w k : Nat) (xs : List Image) :
    (Project.summarize t w k xs).Exact (Keys t w k xs) := by
  apply Answer.congruent (solution _ _)
  intro z
  simp only [Possible,filter,Keys]

theorem small {ys : Bytes} (ok : screen t w k (positions t w) a = some ys) :
    ys.length ≤ min (min w 32768) k := by
  obtain ⟨⟨_,h⟩,rfl⟩ := filter.mp ok
  exact (bound h).1

end Project

end Catalogue

end RCompress.Zlib.Preset
