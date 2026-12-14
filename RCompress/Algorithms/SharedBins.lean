import RCompress.Formats.Deflate.TrainedWriter

namespace RCompress.Deflate.Cache
open PrefixCode Training

structure Bins where
  counts : Array Nat
  stop : Nat
  deriving Repr

def scan (lo hi : Nat) (events : List Nat) : Bins :=
  ⟨events.foldl bump (Array.replicate hi 0),lastUsed lo events⟩

def fill (hi : Nat) (s : Bins) (prior : List Nat) :=
  let n := min hi (lastUsed s.stop prior)
  (prior.foldl bump s.counts).toList.take n

theorem height (lo : Nat) (xs ys : List Nat) :
    lastUsed (lastUsed lo ys) xs = lastUsed lo (xs++ys) := by
  have e (k : Nat) : lastUsed (lastUsed lo ys) xs ≤ k ↔ lastUsed lo (xs++ys) ≤ k := by
    simp only [extent_le,List.forall_mem_append]
    grind
  exact Nat.le_antisymm ((e _).mpr (Nat.le_refl _)) ((e _).mp (Nat.le_refl _))

theorem slice {n hi : Nat} (small : n ≤ hi) (xs ys : List Nat) :
    (histogram hi (ys++xs)).take n = histogram n (xs++ys) := by
  apply List.ext_getElem
  · rw [List.length_take,histogram_size,histogram_size,Nat.min_eq_left small]
  intro i left right
  have live : i < n := by simpa using right
  have good : i < hi := Nat.lt_of_lt_of_le live small
  have e : width ((histogram hi (ys++xs)).take n) i =
      width (histogram n (xs++ys)) i := by
    have a : width ((histogram hi (ys++xs)).take n) i =
        width (histogram hi (ys++xs)) i := by
      simp [width,live]
    rw [a,frequency _ good,frequency _ live,List.count_append,List.count_append,Nat.add_comm]
  rwa [width,width,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
    Option.getD_some,Option.getD_some] at e

theorem exact (lo hi : Nat) (xs ys : List Nat) :
    fill hi (scan lo hi ys) xs = histogram (extent lo hi (xs++ys)) (xs++ys) := by
  simp only [fill,scan,height,← List.foldl_append]
  exact slice (Nat.min_le_left ..) xs ys

theorem limit (hi : Nat) (s : Bins) (xs : List Nat) : (fill hi s xs).length ≤ hi := by
  unfold fill;rw [List.length_take];omega

end RCompress.Deflate.Cache
