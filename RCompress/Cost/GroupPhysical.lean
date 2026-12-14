import RCompress.Experiments.RealList
import RCompress.Cost.GroupProbe

namespace RCompress.Shared.Group.Physical
open Wire Brotli Retention Common Real

/-- At zero postfix and zero direct codes, all positive distances
    through the full 63-bit bound have an admissible spelling. -/
theorem wide {d : Nat} (pos : 0 < d) (lim : d ≤ 2^63-4) :
    (Sharp.params true).allowed (One.tag d) := by
  have low : 4 ≤ d-1+4 := by omega
  have bound : (d-1+4).log2 < 63 := (Nat.log2_lt (by omega)).mpr (by omega)
  obtain ⟨_,_,top⟩ := Distances.high_bounds low
  have legal : (Sharp.params true).Physical := by simp [Sharp.params,Distances.Physical]
  rw [Distances.allowed_cut legal,show (Sharp.params true).cutoff 63 = 138 by decide +kernel]
  simp only [One.tag,One.p,Distances.inverse,show ¬d ≤ 0 by omega,↓reduceIte,
    Distances.scale,Distances.afterDirect,Nat.sub_zero,Nat.pow_zero,
    Nat.div_one,Nat.mod_one,Nat.zero_add,Nat.one_mul]
  omega

def d := Witness.dictionary
def threshold := 2^62-2^56
def win (v : Witness.Family) : Window := ⟨Witness.level v,true⟩
def input (v : Witness.Family) := Real.sample (win v) d (Witness.cut v)

theorem file_limit : d ≤ maxPrefix true := Nat.le_refl _

theorem live (s : Standard) (v : Witness.Family) :
    Realized s d [input v] [Witness.sample v] := by
  have legal : (win v).Valid true := by
    obtain ⟨lo,hi,_⟩ := Witness.parameters v
    exact ⟨lo,by simp [win];omega⟩
  have upper : size (Witness.level v) ≤ size 55 :=
    (Retention.compare (by decide : 10 ≤ 55)).mpr (Witness.parameters v).2.1
  have hit : (Sharp.params true).allowed (One.tag (Real.address (Witness.level v) d)) := by
    apply wide
    · exact Nat.zero_lt_succ _
    · change _ ≤ 36028797018963952 at upper
      unfold Real.address d Witness.dictionary
      omega
  have src := Realized.single (w := win v) (d := d) s legal
    (by simpa only [win] using hit) (Witness.cut v)
  exact src

end RCompress.Shared.Group.Physical
