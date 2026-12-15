import RCompress.Cost.AllowedSlope
import RCompress.Algorithms.StairDecode

namespace RCompress.Deflate.Describe.Number.Cache

structure Series where
  start : Nat
  slope : Nat
  tail : List Nat
  deriving Repr, BEq

def Series.Fits (u : Series) :=
  u.slope ≤ 26 ∧ 8*u.slope ≤ u.start ∧ u.start+69*u.slope ≤ 2226 ∧
    u.tail.length = 5 ∧ Stair.Ordered u.slope u.tail

structure Summary where
  disabled : Option Nat
  live : Option Series
  deriving Repr, BEq

def Summary.Fits (v : Summary) :=
  (∀ a, v.disabled = some a → a ≤ 2226) ∧ (∀ u, v.live = some u → u.Fits)

def diff (f : Curve) (i : Nat) := (f (i+1)).getD 0 - (f i).getD 0

def steps (f : Curve) (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => diff f i :: steps f (i+1) k

def summarize (f : Curve) : Summary :=
  ⟨f 0,(f 1).map fun x => ⟨x,diff f 1,steps f 2 5⟩⟩

def Summary.atPrice (u : Summary) : Curve
  | 0 => u.disabled
  | i+1 => u.live.map fun v => v.start + ((v.slope::v.tail).take i).sum

variable {f : Curve} {i k n a : Nat}

theorem length (f : Curve) (i k : Nat) : (steps f i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [steps,List.length_cons,ih]

theorem slope_order (law : Limit f) (first : f 1 = some a) (pos : 1 ≤ i) (endAt : i+k ≤ 6) :
    Stair.Ordered (diff f i) (steps f (i+1) k) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,h⟩ := law.exists_value first pos (by omega)
    obtain ⟨_,m⟩ := law.exists_value first (by omega : 1 ≤ i+1) (by omega)
    obtain ⟨_,u⟩ := law.exists_value first (by omega : 1 ≤ i+2) (by omega)
    refine ⟨?_,ih (by omega) (by omega)⟩
    rw [diff,diff,h,m,u,Option.getD_some,Option.getD_some,Option.getD_some]
    exact law.step pos (by omega) h m u

theorem valid (law : Limit f) : (summarize f).Fits := by
  refine ⟨fun _ hit => law.base hit,?_⟩
  intro u hit
  obtain ⟨x,first,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨v,second⟩ := law.exists_value first (by decide : 1 ≤ 2) (by decide)
  have le := law.bounds first second
  have eq : diff f 1 = v-x := by rw [diff,first,second];rfl
  refine ⟨by rw [eq];exact le.1,by rw [eq];exact le.2.1,by rw [eq];exact le.2.2,
    length ..,?_⟩
  exact slope_order law first (by decide : 1 ≤ 1) (by decide)

theorem recover_value (law : Limit f) (first : f 1 = some a) (lo : 1 ≤ i)
    (endAt : i+n ≤ 7) (amount : k ≤ n) :
    (f i).getD 0 + ((steps f i n).take k).sum = (f (i+k)).getD 0 := by
  induction k generalizing i n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨_,h⟩ := law.exists_value first lo (by omega)
      obtain ⟨_,m⟩ := law.exists_value first (by omega : 1 ≤ i+1) (by omega)
      have next := ih (i := i+1) (n := n) (by omega) (by omega) (by omega)
      obtain ⟨_,_,shape,_⟩ := law
      have low := shape.increasing i lo (by omega) _ _ h m
      rw [steps,List.take_succ_cons,List.sum_cons,← Nat.add_assoc,diff,show i+(k+1) = i+1+k by omega,
        ← next,h,m,Option.getD_some,Option.getD_some];omega

theorem roundtrip (law : Limit f) (cap : i ≤ 7) :
    (summarize f).atPrice i = f i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [Summary.atPrice,summarize]
    cases hit : f 1 with
    | none =>
      obtain ⟨_,_,shape,_⟩ := law
      have eq := shape.uniform _ (Nat.succ_pos _) cap
      cases hi : f (i+1) <;> simp [hit,hi] at eq ⊢
    | some a =>
      obtain ⟨v,one⟩ := law.exists_value hit (Nat.succ_pos _) cap
      have recov := recover_value law hit (by decide : 1 ≤ 1)
        (show 1+6 ≤ 7 by decide) (by omega : i ≤ 6)
      rw [hit,Nat.add_comm 1 i,one,Option.getD_some,Option.getD_some] at recov
      rw [one]
      exact congrArg some recov

end RCompress.Deflate.Describe.Number.Cache
