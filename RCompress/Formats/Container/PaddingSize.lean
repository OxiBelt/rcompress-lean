import RCompress.Formats.Container.TileCutRegister
import RCompress.Algorithms.ExactPadding

namespace RCompress.Container.Pad
open Wire SelfSize

def Gap (t : Nat) := ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ t = 128^j+j

def Compact (t : Nat) := ∃ n, n < 2^63 ∧ width n+n = t

variable {t k : Nat}

theorem forbidden (hole : Gap t) (n : Nat) : width n+n ≠ t := by
  obtain ⟨j,pos,_,rfl⟩ := hole
  by_cases small : n < 128^j
  · have le : width n ≤ j := Varint.size_iff.mpr ⟨pos,small⟩
    omega
  · have long : ¬ width n ≤ j := fun h => small (Varint.size_iff.mp h).2
    omega

theorem previous (lo : 0 < t) (hi : t ≤ 2^63+8) (many : 1 < widthFor t) :
    128^(widthFor t-1)+(widthFor t-1) ≤ t := by
  obtain ⟨_,bound,fit,_⟩ := optimal lo hi
  apply Nat.le_of_not_gt
  intro early
  have okay : Feasible t (widthFor t-1) := by
    unfold Feasible;omega
  have := smaller okay
  omega

theorem payload_cap (lo : 0 < t) (hi : t ≤ 2^63+8) :
    width (payload t) ≤ widthFor t ∧ payload t < 2^63 ∧ widthFor t+payload t = t := by
  obtain ⟨p,b,u,v⟩ := optimal lo hi
  have le : 128^(widthFor t) ≤ 128^9 := Nat.pow_le_pow_right (by decide) b
  exact ⟨Varint.size_iff.mpr ⟨p,v⟩,by unfold payload;omega,by unfold payload;omega⟩

theorem exception (lo : 0 < t) (hi : t ≤ 2^63+8) :
    width (payload t) < widthFor t ↔ Gap t := by
  obtain ⟨le,_,size⟩ := payload_cap lo hi
  constructor
  · intro strict
    have pos := (fits (payload t)).1
    have h := previous lo hi (by omega)
    have lower : width (payload t) ≤ widthFor t-1 := by omega
    have less := (Varint.size_iff.mp lower).2
    have limit := (optimal lo hi).2.1
    exact ⟨widthFor t-1,by omega,by omega,by omega⟩
  · intro bad
    have := forbidden bad (payload t)
    omega

theorem available (lo : 0 < t) (hi : t ≤ 2^63+8) : Compact t ↔ ¬ Gap t := by
  constructor
  · rintro ⟨n,_,eq⟩ h
    exact forbidden h n eq
  · intro no
    obtain ⟨bound,cap,total⟩ := payload_cap lo hi
    have strict : ¬ width (payload t) < widthFor t := fun h => no ((exception lo hi).mp h)
    exact ⟨_,cap,by omega⟩

end RCompress.Container.Pad

namespace RCompress.Container.Pad
open Wire SelfSize

theorem by_length {x : Nat} {xs : Bytes} (h : Varint.Spells x xs) :
    xs = field xs.length x := by
  induction h with
  | stop b lt =>
    rw [show [b].length = 1 from rfl,field,UInt8.ofNat_toNat]
  | @more x xs b hi rest ih =>
    have positive := rest.bounds.1
    have limit := b.toNat_lt
    have low : 128+(b.toNat-128+128*x)%128 = b.toNat := by omega
    have high : (b.toNat-128+128*x)/128 = x := by omega
    obtain ⟨j,eq⟩ : ∃ j, xs.length = j+1 := ⟨xs.length-1,by omega⟩
    rw [List.length_cons,eq,field,low,high,UInt8.ofNat_toNat,← eq,← ih]

theorem unique {x : Nat} {xs ys : Bytes} (a : Varint.Spells x xs)
    (b : Varint.Spells x ys) (size : xs.length = ys.length) : xs = ys := by
  have ha := by_length a
  rw [size,← by_length b] at ha
  exact ha

variable {t k : Nat}

theorem direct (lo : 0 < t) (hi : t ≤ 2^63+8) (ok : ¬ Gap t) :
    put t = Chunk.put (.padding (payload t)) := by
  have bill := (payload_cap lo hi).1
  have exact : width (payload t) = widthFor t :=
    Nat.le_antisymm bill (Nat.le_of_not_gt (fun lt => ok ((exception lo hi).mp lt)))
  have bits : Varint.put (payload t) = field (widthFor t) (payload t) := by
    rw [← exact]
    exact by_length (Varint.put_spec _)
  simp only [put,chunk,Chunk.put,blobBytes,Piece.put,List.length_replicate,bits]

theorem hole {j : Nat} (pos : 1 ≤ j) (lim : j ≤ 8) :
    widthFor (128^j+j) = j+1 ∧ payload (128^j+j) = 128^j-1 ∧
      width (128^j-1) = j := by
  have growing := growth j
  have high : 128^j ≤ 128^8 := Nat.pow_le_pow_right (by decide) lim
  have next : 128^j+j ≤ 2^63+8 := by omega
  have enough := optimal (t := 128^j+j) (by omega) next
  have upper : widthFor (128^j+j) ≤ j+1 := by
    apply smaller
    unfold Feasible
    rw [Nat.pow_succ]
    omega
  have lower : j < widthFor (128^j+j) := by
    apply Nat.lt_of_not_ge
    intro no
    have exp := Nat.pow_le_pow_right (n := 128) (by decide) no
    unfold Feasible at enough;omega
  have h := growth (j-1)
  refine ⟨by omega,by unfold payload;omega,?_⟩
  have a : width (128^j-1) ≤ j := Varint.size_iff.mpr ⟨pos,by omega⟩
  have b := fits (128^j-1)
  by_cases short : width (128^j-1) ≤ j-1
  · have u := Nat.pow_le_pow_right (n := 128) (by decide) short
    have eq : 128^j = 128^(j-1)*128 := by
      have := Nat.pow_succ 128 (j-1)
      rwa [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at this
    omega
  · omega

end RCompress.Container.Pad
