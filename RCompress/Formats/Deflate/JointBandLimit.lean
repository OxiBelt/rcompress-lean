import RCompress.Formats.Deflate.JointSaturation

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def extra (d : Nat) := (d-1).log2-1

def law (b : Wire.Band) :=
  decide (b.last ≤ 2^(b.width+2) ∧ (b.width = 0 ∨ 2^(b.width+1) < b.base))

theorem alphabet : offsets.all law = true := by decide +kernel

theorem extra_eq {d : Nat} (pos : 0 < d) (high : d ≤ 32768) : distance d = extra d := by
  obtain ⟨b,hit,lo,hi,_⟩ := Wire.Band.locate distances_valid pos (by omega)
  have found := List.all_eq_true.mp alphabet b (List.mem_of_getElem? hit)
  rw [law,decide_eq_true_eq] at found
  rw [distance,Wire.Band.selected_at hit,extra]
  by_cases first : d = 1
  · subst d;rw [← Wire.Band.selected_at hit];rfl
  have nz : d-1 ≠ 0 := by omega
  have bound := (Nat.log2_lt nz).mpr (show d-1 < 2^(b.width+2) by omega)
  rcases found.2 with zero|later
  · omega
  · have low := Nat.log2_lt (k := b.width+1) nz
    omega

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def lastShort (w : Nat) := min 32768 (w-1)
def farKey (w : Nat) := extra (lastShort w)+1
def index (w d : Nat) := if d < w then extra d else farKey w

def key (w : Nat) : Token → Nat
  | .lit _ => 0
  | .copy d _ => index w d

variable {w d e n i : Nat} {r : Request}

theorem short_index (pos : 0 < d) (cap : d ≤ 32768) (small : d < w) :
    extra d < farKey w := by
  have le : d ≤ lastShort w := by unfold lastShort;omega
  have high : lastShort w ≤ 32768 := Nat.min_le_left ..
  have h := mono pos le high
  rw [extra_eq pos cap,extra_eq (by omega) high] at h
  exact Nat.lt_succ_of_le h

theorem index_bound (pos : 0 < d) (cap : d ≤ 32768) (w : Nat) :
    index w d ≤ farKey w := by
  rw [index]
  split
  next h => exact Nat.le_of_lt (short_index pos cap h)
  next => exact Nat.le_refl _

theorem ordered_key (wide : 0 < w) (full : 2*w-2 ≤ r.work.cap)
    (live : 0 < n)
    (one : 0 < d) (two : 0 < e) (dHi : d ≤ 32768) (eHi : e ≤ 32768)
    (same : index w d = index w e) :
    Test.Related coding w r.work.cap (.copy d n) (.copy e n) ∨
    Test.Related coding w r.work.cap (.copy e n) (.copy d n) := by
  have left : d < w → extra d < farKey w := short_index one dHi
  have right : e < w → extra e < farKey w := short_index two eHi
  have h := order (cap := r.work.cap) wide live one two full
  have k := order (cap := r.work.cap) wide live two one full
  rw [Test.usable_iff,extra_eq one dHi,extra_eq two eHi] at h k
  rw [index,index] at same
  by_cases a : d < w
  · rw [ite_eq_left a] at same
    split at same
    next b =>
      rcases Nat.le_total (min w d) (min w e) with le|le
      · exact .inr (k.mpr ⟨Nat.le_of_eq same.symm,le⟩)
      · exact .inl (h.mpr ⟨Nat.le_of_eq same,le⟩)
    next => exact (Nat.ne_of_lt (left a) same).elim
  · rw [ite_eq_right a] at same
    split at same
    next b => exact (Nat.ne_of_lt (right b) same.symm).elim
    next b =>
      rcases Nat.le_total (extra d) (extra e) with le|le
      · exact .inl (h.mpr ⟨le,by omega⟩)
      · exact .inr (k.mpr ⟨le,by omega⟩)

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def retainedLimit (w : Nat) := min w (min 14 (farKey w+1))

theorem bound {r : Request} (wide : 0 < r.width) (full : 2*r.width-2 ≤ r.work.cap)
    (i n : Nat) : (keep r i n).length ≤ retainedLimit r.width := by
  have unique : ((keep r i n).map (key r.width)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (distinct r i n).imp_of_mem
    intro t u ht hu apart eq
    obtain ⟨d,rfl,one,_,dHi,live⟩ := member ht
    obtain ⟨e,rfl,two,_,eHi,_⟩ := member hu
    exact (ordered_key (r := r) wide full live one two dHi eHi eq).elim apart.1 apart.2
  have card := unique.length_le_of_subset (l₂ := List.range (farKey r.width+1)) (by
    intro k hit
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨d,rfl,lo,_,hi,_⟩ := member mem
    exact List.mem_range.mpr (Nat.lt_succ_of_le (index_bound lo hi _)))
  rw [List.length_map,List.length_range] at card
  have first := width wide i n
  have second := fourteen wide full i n
  unfold retainedLimit;omega

end RCompress.Deflate.JointFixed
