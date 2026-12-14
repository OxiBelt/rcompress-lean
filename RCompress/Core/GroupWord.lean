import RCompress.Cost.MaximumCut

namespace RCompress.Brotli.Common

def Anchor.Bounded (x : Anchor) :=
  ∀ i, x = .atLevel i → 10 ≤ i ∧ i ≤ 62

theorem Anchor.combine {x y : Anchor} (a : x.Bounded) (b : y.Bounded) :
    (x.intersect y).Bounded := by
  cases x <;> cases y <;> simp [Bounded,intersect] at a b ⊢ <;> grind

theorem Anchor.restored {x : Anchor} (ok : x.Bounded) :
    x.number < 64 ∧ restore x.number = x := by
  cases x with
  | free | blocked => decide
  | atLevel i =>
    have := ok i rfl
    simp [number,restore,show i-8 ≠ 0 by omega,show i-8 ≠ 1 by omega]
    omega

theorem Client.anchor {d : Nat} {x : Client} (ok : x.Valid d) :
    (x.test d).interior.Bounded := by
  have lo := ok.1
  have hi := Nat.le_trans ok.2.1 ok.2.2.1
  unfold test
  repeat' split
  all_goals simp [Anchor.Bounded,lo,hi]

def Test.Bounded (x : Test) := x.cap < 2^62 ∧ x.interior.Bounded

theorem bounded {d : Nat} {xs : List Client} (ok : Valid d xs) (bound : d < 2^62) :
    (reduce d xs).Bounded := by
  induction xs with
  | nil => exact ⟨bound,by simp [Anchor.Bounded,reduce]⟩
  | cons h t ih =>
    rw [Valid,List.forall_mem_cons] at ok
    obtain ⟨le,valid⟩ := ih ok.2
    exact ⟨Nat.lt_of_le_of_lt (Nat.min_le_right ..) le,Anchor.combine (Client.anchor ok.1) valid⟩

def encode (x : Test) := BitVec.ofNat 68 (x.last*64+x.interior.number)

def expand (v : BitVec 68) : Test :=
  ⟨v.toNat/64,Anchor.restore (v.toNat%64),.free⟩

theorem exact {x : Test} (ok : x.Bounded) :
    expand (encode x) = ⟨x.last,x.interior,.free⟩ := by
  obtain ⟨limit,back⟩ := Anchor.restored ok.2
  have le := Nat.lt_of_le_of_lt (Test.bound x.maximum.1) ok.1
  have word : (encode x).toNat = x.last*64+x.interior.number := by
    rw [encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt];omega
  rw [expand,word,show (x.last*64+x.interior.number)/64 = x.last by omega,
    show (x.last*64+x.interior.number)%64 = x.interior.number by omega,back]

theorem answer {d c : Nat} {xs : List Client} (ok : Valid d xs) (bound : d < 2^62) :
    (expand (encode (gather d xs))).admit c = true ↔ Supports d c xs := by
  rw [fold,exact (bounded ok bound),Test.normalize,characterization ok]

end RCompress.Brotli.Common
