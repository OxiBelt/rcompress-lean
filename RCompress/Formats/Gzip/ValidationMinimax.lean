import RCompress.Formats.Gzip.ValidationExterior

namespace RCompress.Gzip.Subfields.Check.General

/-- Allow only this much excess on every valid input of a fixed byte count. -/
def Cap (p : Reader) (n loss : Nat) :=
  ∀ ys, Subfields.valid ys → (bytes ys).length = n →
    (p.run (bytes ys)).2.length ≤ 3*ys.length+loss

variable {p : Reader} {n : Nat}

theorem every_high (correct : p.Correct n) (cap : Cap p n 764)
    (ps : List Subfield) (f : Subfield) (xs : List Subfield)
    (ok : Subfields.valid (ps++f::xs)) (size : (bytes (ps++f::xs)).length = n) :
    (bytes ps).length+3 ∈ (p.run (bytes (ps++f::xs))).2 := by
  induction measure : ps.length using Nat.strongRecOn generalizing ps f xs with
  | ind k ih =>
    apply Classical.byContradiction
    intro omitted
    have valid : p.Correct (bytes (ps++f::xs)).length := by rwa [size]
    obtain ⟨g,ys,alt,len,long,hit,paid⟩ := flip ok valid omitted
    have same := len.trans size
    let tr := (p.run (bytes (ps++g::ys))).2
    have prefix_ok : Checked tr 0 ps := by
      intro left a right eq
      have small : left.length < k := by
        rw [eq,List.length_append,List.length_cons] at measure
        omega
      have join : ps++g::ys = left++a::(right++g::ys) := by rw [eq,List.append_assoc];rfl
      rw [join] at alt same
      rw [Nat.zero_add]
      unfold tr
      rw [join]
      exact ih _ small left a _ alt same rfl
    have all := (origin (image alt.1)).mpr (observation correct same)
    have lower := combined alt all prefix_ok hit long
    have upper := cap _ alt same
    omega

theorem no_improvement (correct : p.Correct n) (cap : Cap p n 764)
    {xs : List Subfield} (ok : Subfields.valid xs) (size : (bytes xs).length = n) :
    3*xs.length ≤ (p.run (bytes xs)).2.length := by
  have fields : Checked (p.run (bytes xs)).2 0 xs := by
    rintro ps f ys rfl
    rw [Nat.zero_add]
    exact every_high correct cap ps f ys ok size
  have all := (origin (image ok.1)).mpr (observation correct size)
  obtain ⟨_,nd,sub,eq,_⟩ := all_charges ok.1 all fields
  rw [← eq]
  exact nd.length_le_of_subset sub

end RCompress.Gzip.Subfields.Check.General

namespace RCompress.Gzip.Subfields.Check.General

def Saves (p : Reader) (n : Nat) :=
  ∃ xs, Subfields.valid xs ∧ (bytes xs).length = n ∧
    (p.run (bytes xs)).2.length < 3*xs.length

def Achievable (n loss : Nat) := ∃ p : Reader, p.Correct n ∧ Saves p n ∧ Cap p n loss

theorem necessity {n loss : Nat} (ok : Achievable n loss) :
    65284 ≤ n ∧ n < 65536 ∧ 765 ≤ loss := by
  obtain ⟨p,correct,⟨xs,good,rfl,strict⟩,uniform⟩ := ok
  refine ⟨?_,good.2,?_⟩
  · apply Nat.le_of_not_gt
    intro early
    have lower := optimal good.1 early (observation correct rfl)
    rw [count good.1] at lower
    omega
  · apply Nat.le_of_not_gt
    intro tooLow
    have cheap : Cap p (bytes xs).length 764 := by
      intro ys valid size
      have := uniform ys valid size
      omega
    exact Nat.not_le_of_lt strict (no_improvement correct cheap good rfl)

theorem attained {n loss : Nat} (lo : 65284 ≤ n) (hi : n < 65536) (room : 765 ≤ loss) :
    Achievable n loss := by
  let l := UInt8.ofNat (n-65284)
  have ok : l.toNat = n-65284 := by
    rw [show l = UInt8.ofNat (n-65284) from rfl,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have same : (bytes (Fan.layout l 0)).length = n := by rw [Fan.extent];omega
  have result := Fan.improves l
  refine ⟨Fan.reuse l,by rw [← same];exact result.1,?_,?_⟩
  · exact ⟨_,Fan.well (by omega) _,same,by rw [Fan.mass,UInt8.toNat_zero];exact result.2⟩
  · intro ys valid size
    exact Nat.le_trans (Fan.uniform l ys valid (size.trans same.symm)) (Nat.add_le_add_left room _)

theorem minimax (n loss : Nat) :
    Achievable n loss ↔ 65284 ≤ n ∧ n < 65536 ∧ 765 ≤ loss :=
  ⟨necessity,fun h => attained h.1 h.2.1 h.2.2⟩

end RCompress.Gzip.Subfields.Check.General
