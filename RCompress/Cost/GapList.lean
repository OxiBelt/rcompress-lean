import RCompress.Cost.PowerGap

namespace RCompress.Brotli.Common

def delta (i j : Nat) := 2^j - 2^i
def highest (i n : Nat) := (2^i+n).log2
def greatest (i n : Nat) := delta i (highest i n)

variable {i j n c : Nat}

theorem positive (i n : Nat) : 0 < 2^i+n := Nat.add_pos_left (Nat.two_pow_pos i) _

theorem within : j ≤ highest i n ↔ 2^j ≤ 2^i+n := Nat.le_log2 (Nat.ne_of_gt (positive i n))

theorem ge (i n : Nat) : i ≤ highest i n := within.mpr (Nat.le_add_right ..)

theorem add_delta (ok : i ≤ j) : 2^i + delta i j = 2^j :=
  Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) ok)

theorem growth (lt : i < j) : 0 < delta i j := by
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from lt)
  have pos := Nat.two_pow_pos i
  rw [Nat.pow_succ] at hi
  unfold delta;omega

theorem greatest_spec (i n : Nat) :
    Gap i (greatest i n) ∧ greatest i n ≤ n ∧
    ∀ c, Gap i c → c ≤ n → c ≤ greatest i n := by
  have power := add_delta (ge i n)
  have fits : 2^highest i n ≤ 2^i+n := within.mp (Nat.le_refl _)
  refine ⟨⟨_,power⟩,by unfold greatest;omega,?_⟩
  rintro c ⟨j,eq⟩ le
  have hi : j ≤ highest i n := within.mpr (by omega)
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  unfold greatest;omega

def gaps (i n : Nat) := (List.range' (i+1) (highest i n-i)).map (delta i)

theorem gaps_iff : c ∈ gaps i n ↔ 0 < c ∧ c ≤ n ∧ Gap i c := by
  rw [gaps,List.mem_map]
  constructor
  · rintro ⟨j,mem,rfl⟩
    obtain ⟨_,lo,eq⟩ := List.mem_range'.mp mem
    have lt : i < j := by omega
    have cap := within.mp (show j ≤ highest i n by omega)
    have eqn := add_delta (Nat.le_of_lt lt)
    exact ⟨growth lt,by omega,_,eqn⟩
  · rintro ⟨pos,le,j,eq⟩
    have lt := jump pos eq
    have cap := within.mpr (show 2^j ≤ 2^i+n by omega)
    exact ⟨j,List.mem_range'.mpr ⟨j-i-1,by omega,by omega⟩,by unfold delta;omega⟩

theorem gap_count (i n : Nat) :
    (gaps i n).length = highest i n-i ∧ (gaps i n).Pairwise (· < ·) := by
  refine ⟨by simp [gaps],?_⟩
  rw [gaps,List.pairwise_map]
  apply (List.pairwise_lt_range' ..).imp_of_mem
  intro x y hx _ lt
  obtain ⟨_,_,eq⟩ := List.mem_range'.mp hx
  have low := add_delta (show i ≤ x by omega)
  have hi := add_delta (show i ≤ y by omega)
  have strict := growth lt
  unfold delta at *
  omega

end RCompress.Brotli.Common
