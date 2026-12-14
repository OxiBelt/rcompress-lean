import RCompress.Prefix.IntervalSelect
import RCompress.Prefix.ProfileMinimum

namespace RCompress.PrefixCode.Threshold.Cache
open Enumerate

def index (t : Cache) (r b : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => before t (r-1) b a + index t (r-1) (b-a) xs

def extract (t : Cache) : Nat → Nat → Nat → Nat → List Nat
  | 0,_,_,_ => []
  | r+1,p,b,k =>
    let (a,i) := pick t r p b k
    a :: extract t r a (b-a) i

variable {n r p b k : Nat} {xs : List Nat}

theorem index_eq (cap : n ≤ 10) (level : r ≤ n) (budget : b ≤ 254)
    (valid : Legal r p b xs) :
    index (build n) r b xs = Enumerate.rank b xs := by
  induction xs generalizing r p b with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨rfl,⟨_,tail⟩,room⟩ := valid
    rw [List.length_cons] at level
    rw [List.sum_cons] at room
    rw [List.length_cons,index,Nat.add_sub_cancel,prefix_eq cap level budget (by omega),
      ih (p := a) (by omega) (by omega) ⟨rfl,tail,by omega⟩,Enumerate.rank]

theorem extract_eq (cap : n ≤ 10) (level : r ≤ n) (budget : b ≤ 254)
    (valid : k < count r p b) :
    extract (build n) r p b k = unrank r p b k := by
  induction r generalizing p b k with
  | zero => rfl
  | succ r ih =>
    rw [extract,interval cap level budget valid,unrank]
    rw [count] at valid
    obtain ⟨bound,lo,hi⟩ := located valid
    dsimp only
    congr 1
    refine ih (by omega) (by omega) ?_
    omega

def save (t : Cache) (b : Nat) (ws : List Nat) : Nat :=
  index t 10 b (profile ws)

/-- A selected budget and capacity can cover all books or a restricted
    inventory. Reject spare ordinals at the interface. -/
def load (t : Cache) (b limit : Nat) (i : Nat) : Option Row :=
  if i < limit then some ((extract t 10 1 b i).map Nat.toUInt8).toArray else none

theorem roundtrip {limit : Nat} {ws : List Nat} (budget : b ≤ 254)
    (classes : count 10 1 b = limit) (ok : Legal 10 1 b (profile ws)) :
    load (build 10) b limit (save (build 10) b ws) = some (row ws) := by
  obtain ⟨bound,inv⟩ := encode ok
  rw [save,index_eq (by decide) (by decide) budget ok,load,
    ite_eq_left (Nat.lt_of_lt_of_eq bound classes),extract_eq (by decide) (by decide) budget bound,
    inv,row_profile]

theorem exact {ws : List Nat} (ok : Full ws) :
    load (build 10) 254 classes (save (build 10) 254 ws) = some (row ws) :=
  roundtrip (by decide) Series.cardinal (legal ok)

end RCompress.PrefixCode.Threshold.Cache
