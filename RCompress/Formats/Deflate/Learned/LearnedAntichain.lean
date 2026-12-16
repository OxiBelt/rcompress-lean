import RCompress.Formats.Deflate.Learned.LearnedDistanceOrder
import RCompress.Formats.Deflate.Learned.LearnedPriceDip

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic

def nearSlots (w : Nat) :=
  let j := symbol (w-1)
  if w ≤ 1 then 0 else min (j+1) (14+extra j)

def slots (w : Nat) := min 27 (nearSlots w+1)

def key (b : Books) (w d : Nat) :=
  min (index (hole b) (fee b d)) (if d < w then symbol d else nearSlots w)

variable {b : Books} {w d e : Nat} {ds : List Nat}

theorem clipped (ok : Live b d) :
    index (hole b) (fee b d) < 14+extra (symbol d) := by
  have bound : width b (symbol d) ≤ 15 :=
    (PrefixCode.width_spec ok.2.2).depth_le b.right
  have small := (skipped b).2.1
  unfold index fee charge
  split <;> omega

theorem near (ok : Live b d) (small : d < w) : key b w d < nearSlots w := by
  have one := ok.1
  have le : symbol d ≤ symbol (w-1) := Wire.Band.find_mono _ (by omega)
  have less := clipped ok
  simp only [key,ite_eq_left small,nearSlots,ite_eq_right (show ¬w ≤ 1 by omega)]
  unfold extra at *
  omega

theorem inside (w : Nat) (ok : Live b d) : key b w d < slots w := by
  have one := (rank ok.has).1
  rw [slots]
  refine Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt (Nat.min_le_left ..) one,?_⟩
  by_cases active : d < w
  · exact Nat.lt_succ_of_lt (near ok active)
  · rw [key,ite_eq_right active]
    exact Nat.lt_succ_of_le (Nat.min_le_right ..)

theorem increasing (one : Live b d) (two : Live b e)
    (apart : (order b w).apart d e) (le : d ≤ e) : key b w d < key b w e := by
  have ⟨_,lower,smaller,short⟩ := ordered apart le
  have cheap : index (hole b) (fee b d) < index (hole b) (fee b e) :=
    Nat.lt_of_not_ge (fun no => (Nat.not_le_of_gt lower)
      ((Learned.compare two.has one.has).mp no))
  have less := near one short
  rw [key,ite_eq_left short,key]
  split
  · omega
  next far => rw [key,ite_eq_left short] at less;omega

theorem same_key (one : Live b d) (two : Live b e) (eq : key b w d = key b w e) :
    Beats b w d e ∨ Beats b w e d := by
  by_cases a : Beats b w d e
  · exact .inl a
  by_cases c : Beats b w e d
  · exact .inr c
  rcases Nat.le_total d e with le|le
  · exact (Nat.ne_of_lt (increasing one two ⟨a,c⟩ le) eq).elim
  · exact (Nat.ne_of_lt (increasing two one ⟨c,a⟩ le) eq.symm).elim

theorem enough (ok : Distinct b w ds) : ds.length ≤ slots w := by
  have unique : (ds.map (key b w)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (p := ok.2) ?_
    intro i j yes hit no eq
    exact Or.elim (same_key (ok.1 _ yes) (ok.1 _ hit) eq) no.1 no.2
  have bound : ds.map (key b w) ⊆ List.range (slots w) := by
    intro k mem
    obtain ⟨d,seen,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (inside w (ok.1 d seen))
  simpa using unique.length_le_of_subset bound

end RCompress.Deflate.Learned.Skyline
