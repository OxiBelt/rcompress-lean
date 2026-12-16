import RCompress.Formats.Brotli.Reference.TableExtent

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

theorem oneCost {α : Type} {x : α} {xs : List α}
    (put : α → Bytes) (inList : x ∈ xs) :
    (put x).length ≤ (xs.flatMap put).length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp inList with rfl|hit
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih hit) (Nat.le_add_left ..)

theorem twoCosts {α : Type} {x y : α} {xs : List α}
    (put : α → Bytes) (a : x ∈ xs) (b : y ∈ xs) (diff : x ≠ y) :
    (put x).length+(put y).length ≤ (xs.flatMap put).length := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp a with rfl|left
    · rcases List.mem_cons.mp b with rfl|right
      · contradiction
      · exact Nat.add_le_add_left (oneCost put right) _
    · rcases List.mem_cons.mp b with rfl|right
      · rw [Nat.add_comm (put x).length]
        exact Nat.add_le_add_left (oneCost put left) _
      · exact Nat.le_trans (ih left right) (Nat.le_add_left ..)

theorem fullWords {w : Words} {n : Nat} (ok : w.Valid) (lo : 4 ≤ n)
    (amount : population w.expand.depths n = 32768) : 131100 ≤ w.put.length := by
  have hi := WordList.in_bounds (n := n) (i := 32767) (Words.valid ok) (by omega)
  rw [WordList.address] at hi
  have size : w.expand.data.size = w.data.length := by simp [Words.expand]
  rw [size] at hi
  rw [Words.put,List.length_append,ok.1]
  omega

theorem fullRecipes {r : Recipes} (many : r.expand.size = 255) : 769 ≤ r.put.length := by
  rw [Recipes.expand_size] at many
  rw [recipeBytes,many];omega

end Boundary

end RCompress.Brotli.Singleton
