import RCompress.Formats.Zstd.Huffman.DualEncode
import RCompress.Prefix.Histogram

namespace RCompress.Zstd.Huffman.Dyadic
open Wire PrefixCode FSE

/-- A complete five-bit price tree yields an accuracy-five FSE table.
    These widths price the sequence of *weights*, not literal bytes. -/
abbrev Full (ls : List Nat) := PM.Complete 12 5 ls

def distribution (ls : List Nat) : Distribution :=
  ls.map fun k => Int.ofNat (2^(5-k))
def describe (ls : List Nat) : Description := ⟨5,distribution ls⟩
def machine (ls : List Nat) := build 5 (distribution ls)

variable {ls : List Nat} {i : Nat}

theorem fits (ls : List Nat) : FSE.Fits (PM.area 5 ls) (distribution ls) := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    have pos := Nat.two_pow_pos (5-k)
    simp only [distribution,PM.area,List.map_cons,List.sum_cons,FSE.Fits,
      Int.ofNat_eq_natCast,Int.natAbs_natCast,Nat.add_sub_cancel_left] at *
    exact ⟨by omega,by omega,by omega,ih⟩

theorem count (ls : List Nat) :
    (distribution ls).filter (· != 0) = distribution ls := by
  apply List.filter_eq_self.mpr
  intro p mem
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp mem
  apply bne_iff_ne.mpr
  intro ne
  have lost := congrArg Int.natAbs ne
  change 2^(5-n) = 0 at lost
  exact Nat.ne_of_gt (Nat.two_pow_pos _) lost

theorem valid (ok : Full ls) : (describe ls).Valid 6 12 := by
  have exact := fits ls
  rw [← PM.occupancy ok.active,ok.filled] at exact
  have size : (distribution ls).length = 12 := by simp [distribution,ok.size]
  have two : multiple (distribution ls) := by rw [multiple,count,size];decide
  exact ⟨show 5 ≤ 5 by decide,show 5 < 21 by decide,show 5 ≤ 6 by decide,Nat.le_of_eq size,two,exact⟩

theorem prices (ok : Full ls) (lt : i < 12) :
    0 < width ls i ∧ width ls i ≤ 5 ∧
      massAt (distribution ls) i = 2^(5-width ls i) := by
  have inside : i < ls.length := by rw [ok.size];exact lt
  have eq := List.getElem?_eq_getElem inside
  have m := ok.active _ (List.getElem_mem inside)
  simp [massAt,distribution,width,eq,m]

theorem layout (ok : Full ls) (lt : i < 12) : (machine ls).Layout i := by
  have pos : 0 < massAt (describe ls).weights i := by
    change 0 < massAt (distribution ls) i
    rw [(prices ok lt).2.2];exact Nat.two_pow_pos _
  have legal : FSE.Fits (2^5) (distribution ls) := (valid ok).2.2.2.2.2
  have enough := (valid ok).2.2.2.2.1
  have full := strict_mass enough i
  have equal : ((describe ls).weights.map Int.natAbs).sum = 2^5 := by
    rw [describe];dsimp only;rw [distribution,List.map_map]
    simp only [Function.comp_def,Int.ofNat_eq_natCast,Int.natAbs_natCast]
    exact (PM.occupancy ok.active).symm.trans ok.filled
  rw [equal] at full
  exact built_layout (log := 5) (by decide) legal pos full

theorem source (ok : Full ls) (lt : i < 12) :
    ((machine ls).source i).length = 2^(5-width ls i) := by
  have legal : FSE.Fits (2^5) (distribution ls) := (valid ok).2.2.2.2.2
  have len : (symbols 5 (distribution ls)).toList.length = 2^5 := by simp [symbols,scatter_size]
  rw [machine,built_source (by decide) legal,
    (positions_spec _ _ _ (Nat.le_of_eq len.symm)).1,List.take_of_length_le (Nat.le_of_eq len),
    symbols_count (by decide) legal,(prices ok lt).2.2]

theorem width_eq {d j : Nat} (pos : 0 < d) (cap : d ≤ 5) (live : j < 2^(5-d)) :
    ((Split.normalized 5 (2^(5-d))).span j).width = d := by
  have power : 2^((2^(5-d)).log2+1) = 2^(5-d)*2 := by rw [Nat.log2_two_pow,Nat.pow_succ]
  have wide : (Split.normalized 5 (2^(5-d))).wide = 2^(5-d) := by
    simp only [Split.normalized,power];omega
  rw [Split.span,ite_eq_left (show j < (Split.normalized 5 (2^(5-d))).wide from wide.symm ▸ live)]
  simp [Split.normalized];omega

theorem edge {x y : Nat} {bs : Bits} (ok : Full ls) (lt : i < 12)
    (step : (machine ls).Edge x i y bs) : bs.length = width ls i := by
  obtain ⟨band,eq,_,code⟩ := step
  have seen := Table.source_mem eq
  obtain ⟨j,a,b⟩ := List.mem_iff_getElem.mp seen
  have hit := List.getElem?_eq_getElem a
  rw [b] at hit
  have found := (layout ok lt).2.2 j a x hit
  rw [eq] at found
  have same := (Cell.mk.inj (Option.some.inj found)).2
  have cost : bs.length = band.width := by simpa using code.1
  rw [cost,same,Table.split,source ok lt]
  rw [source ok lt] at a
  exact width_eq (prices ok lt).1 (prices ok lt).2.1 a

end RCompress.Zstd.Huffman.Dyadic
