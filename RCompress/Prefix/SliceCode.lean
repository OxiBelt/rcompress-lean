import RCompress.Prefix.SliceLayout
import RCompress.Prefix.ProfileCode

namespace RCompress.PrefixCode.Threshold.Slice
open Enumerate

/-- A pricing oracle is only needed on reachable cells. -/
abbrev Oracle := Nat → Nat → Nat → Nat

def Correct (B : Nat) (f : Oracle) := B ≤ 254 ∧
  ∀ j b x, j ≤ 9 → Ready B j b x → f j b x = price (9-j) b x

theorem prepared {B w : Nat} (cap : Covers B w) :
    Correct B (lookup (make (Cache.build 10) B w) B) :=
  ⟨cap.1,fun _ _ _ => lookup_eq cap⟩

def save (f : Oracle) (j b : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => f j b a + save f (j+1) (b-a) xs

def extract (f : Oracle) (j p b k : Nat) : Nat → List Nat
  | 0 => []
  | r+1 =>
    let (a,i) := Cache.search (f j b) k 0 (min b (2*p)) 0 8
    a :: extract f (j+1) a (b-a) i r

variable {B b r j p k : Nat} {f : Oracle} {xs : List Nat}

theorem save_eq (prices : Correct B f) (ok : Legal r p b xs)
    (phase : r+j = 10) (live : Reach j (B-b) (2*p)) (budget : b ≤ B) :
    save f j b xs = Enumerate.rank b xs := by
  induction xs generalizing b r j p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨rfl,⟨possible,path⟩,room⟩ := ok
    rw [List.length_cons] at phase
    rw [List.sum_cons] at room
    have valid : Ready B j b a := ⟨budget,by omega,down live possible⟩
    rw [save,prices.2 _ _ _ (by omega) valid,price,show 9-j = xs.length by omega,
      ih (r := xs.length) ⟨rfl,path,by omega⟩ (by omega) (descend valid) (by omega),
      Enumerate.rank]

theorem choose (prices : Correct B f) (valid : k < count (r+1) p b)
    (phase : r+1+j = 10) (live : Reach j (B-b) (2*p)) (budget : b ≤ B) :
    let g := fun a => count r a (b-a)
    let a := select g (min b (2*p)+1) k
    Cache.search (f j b) k 0 (min b (2*p)) 0 8 = (a,k-prefixSum g a) := by
  rw [count] at valid
  obtain ⟨bound,lo,hi⟩ := located valid
  let g := fun a => count r a (b-a)
  let a := select g (min b (2*p)+1) k
  change a < min b (2*p)+1 at bound
  change prefixSum g a ≤ k at lo
  change k < prefixSum g a + g a at hi
  have cap := prices.1
  have same (x : Nat) (le : x ≤ min b (2*p)) : f j b x = prefixSum g x := by
    rw [prices.2 j b x (by omega) ⟨budget,by omega,down live (by omega)⟩,
      show 9-j = r by omega]
    rfl
  have cut (x : Nat) (_ : 0 ≤ x) (le : x ≤ min b (2*p)) : f j b x ≤ k ↔ x ≤ a := by
    rw [same _ le]
    constructor
    · intro yes
      by_cases eq : x ≤ a
      · exact eq
      have := monotone (f := g) (i := a+1) (j := x) (by omega)
      rw [prefixSum] at this
      omega
    · intro small
      exact Nat.le_trans (monotone small) lo
  have room : a ≤ min b (2*p) := by omega
  have hit := Cache.search_eq (Nat.zero_le _) room (by omega : min b (2*p)-0 < 2^8) cut
  rw [same a room,same 0 (Nat.zero_le _)] at hit
  exact hit

theorem extract_eq (prices : Correct B f) (valid : k < count r p b)
    (phase : r+j = 10) (live : Reach j (B-b) (2*p)) (budget : b ≤ B) :
    extract f j p b k r = unrank r p b k := by
  induction r generalizing b j p k with
  | zero => rfl
  | succ r ih =>
    rw [extract,choose prices valid phase live budget,unrank]
    rw [count] at valid
    obtain ⟨bound,lo,hi⟩ := located valid
    dsimp only
    congr 1
    apply ih (by omega) (by omega) _ (by omega)
    exact descend ⟨budget,by omega,down live (by omega)⟩

def load (f : Oracle) (B limit k : Nat) : Option Row :=
  if k < limit then some ((extract f 0 1 B k 10).map Nat.toUInt8).toArray else none

theorem roundtrip {limit : Nat} {ws : List Nat} (prices : Correct B f)
    (classes : count 10 1 B = limit) (ok : Legal 10 1 B (profile ws)) :
    load f B limit (save f 0 B (profile ws)) = some (row ws) := by
  have live : Reach 0 (B-B) (2*1) := by rw [Nat.sub_self]; exact .root (by decide)
  obtain ⟨bound,inv⟩ := encode ok
  rw [save_eq prices ok (by decide) live (Nat.le_refl _),load,
    ite_eq_left (Nat.lt_of_lt_of_eq bound classes),
    extract_eq prices bound (by decide) live (Nat.le_refl _),inv,row_profile]

end RCompress.PrefixCode.Threshold.Slice
