import RCompress.Cost.ResidualCut
import RCompress.Prefix.MassSubset

namespace RCompress.Deflate.Describe.Number
open PrefixCode
open RCompress.Deflate.Dynamic (Metadata scatter)

theorem bounded (m : Metadata) (i : Nat) : prices m i ≤ 7 := by
  by_cases pos : 0 < prices m i
  · exact (width_spec pos).depth_le m.safe
  · omega

theorem disjoint (m : Metadata) (live : 0 < prices m 18) : Separate (prices m) := by
  have small : ∀ i ∈ [0,17,18], i < (scatter m.fields).length := by
    simp [scatter]
  have used := portion m.safe (members := [0,17,18]) (by decide) small
  change scaledUnit 7 (prices m 0) +
    (scaledUnit 7 (prices m 17)+(scaledUnit 7 (prices m 18)+0)) ≤ _ at used
  unfold Separate
  by_cases a : prices m 0 = 1
  · right
    intro b
    rw [a,b] at used
    have := Nat.two_pow_pos (7-prices m 18)
    simp [scaledUnit,Nat.ne_of_gt live] at used
    omega
  · exact Or.inl a

def skip (p : Prices) (n : Nat) :=
  n%138 = 0 ∨ 5*(p 18+7) ≤ 2*(n%138) ∨ 32 ≤ n%138 ∨ (31 ≤ n%138 ∧ Separate p)

instance (p : Prices) (n : Nat) : Decidable (skip p n) := by
  unfold skip Separate;infer_instance

theorem closed {p : Prices} {n w : Nat} {seed : Bool} {c : Counts}
    (low : p 18 ≤ 7) (live : Range p w n) (ok : Legal p w seed n c) (done : skip p n) :
    bill p w (pureLong n) ≤ bill p w c := by
  rcases bracket ok low with same|yes
  · rcases done with multiple|density|other
    · exact after p w (by unfold height;omega)
    · exact floor_price ok same density
    · exact residue ok same low live other
  · exact yes

theorem canonical (m : Metadata) {n w : Nat} {seed : Bool} {c : Counts}
    (live : Range (prices m) w n) (high : 31 ≤ n%138)
    (ok : Legal (prices m) w seed n c) :
    bill (prices m) w (pureLong n) ≤ bill (prices m) w c :=
  closed (bounded ..) live ok (Or.inr (Or.inr (Or.inr ⟨high,disjoint m live.2.1⟩)))

end RCompress.Deflate.Describe.Number
