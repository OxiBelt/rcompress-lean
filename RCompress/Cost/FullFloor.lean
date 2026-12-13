import RCompress.Algorithms.WeightBank

namespace RCompress.Zstd.Huffman.Dyadic
open Wire PrefixCode FSE

theorem richField (n x : Nat) (pos : 1 ≤ n) (lo : 2 ≤ x) :
    (n+4).log2 ≤ (putBound (n+1) x).length := by
  have bounds := thresholds (m := n+1) (by omega)
  have atLeast : 1 ≤ (n+1).log2 :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  have big : 2 ≤ half (n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) atLeast
  have large : (n+4).log2 < (n+1).log2+1+1 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_succ,Nat.pow_succ]
    change n+4 < half (n+1)*2*2;omega
  rw [putBound]
  split
  next small =>
    rw [low_length,Nat.le_iff_lt_add_one]
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_succ]
    change n+4 < half (n+1)*2;omega
  split <;> simp <;> omega

def floors : Nat → Nat
  | 0 => 0
  | n+1 => (n+1+4).log2 + floors n

def costHeader (ls : List Nat) :=
  (putCounts (PM.area 5 ls) (distribution ls)).length

theorem headCost (k : Nat) (ks : List Nat) :
    (PM.area 5 (k::ks)+4).log2 + costHeader ks ≤ costHeader (k::ks) := by
  let m := 2^(5-k)
  have pos : 0 < m := Nat.two_pow_pos _
  have live : Int.ofNat m ≠ 0 := fun eq => Nat.ne_of_gt pos (congrArg Int.natAbs eq)
  rw [PM.area_cons]
  change _ ≤ (putCounts (m+PM.area 5 ks) (Int.ofNat m :: distribution ks)).length
  rw [putCounts,ite_eq_right live,List.length_append,
    show (Int.ofNat m).natAbs = m from rfl,Nat.add_sub_cancel_left]
  exact Nat.add_le_add (richField (m+PM.area 5 ks) (↑m+1:Int).toNat (by omega) (by omega)) (Nat.le_refl _)

theorem baseFloor (ls : List Nat) :
    ls.length ≤ PM.area 5 ls ∧ floors ls.length ≤ costHeader ls := by
  induction ls with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons k ks ih =>
    have mass : (k::ks).length ≤ PM.area 5 (k::ks) := by
      rw [PM.area_cons,List.length_cons]
      have := Nat.two_pow_pos (5-k);omega
    refine ⟨mass,Nat.le_trans ?_ (headCost k ks)⟩
    rw [List.length_cons,floors]
    apply Nat.add_le_add _ ih.2
    exact (Nat.le_log2 (by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.add_le_add_right mass 4))

theorem floor37 {ls : List Nat} (ok : Full ls) : 37 ≤ costHeader ls := by
  have len := ok.size
  have area := (PM.occupancy ok.active).symm.trans ok.filled
  obtain ⟨a,b,c,ks,rfl⟩ : ∃ a b c ks, ls = a::b::c::ks := by
    cases ls with
    | nil => simp at len
    | cons a ls =>
      cases ls with
      | nil => simp at len
      | cons b ls =>
        cases ls with
        | nil => simp at len
        | cons c ks => exact ⟨a,b,c,ks,rfl⟩
  have tail : ks.length = 9 := by simp at len;omega
  have m := (baseFloor (c::ks)).1
  rw [List.length_cons,tail] at m
  have left : 16 ≤ PM.area 5 (b::c::ks) := by
    have pos := (ok.active a (by simp)).1
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5-a ≤ 4)
    rw [PM.area_cons] at area;omega
  have right : 12 ≤ PM.area 5 (c::ks) := by
    have pow (x) (mem : x ∈ a::b::c::ks) : 2^(5-x) ≤ 8 ∨ 2^(5-x) = 16 := by
      have pos := (ok.active x mem).1
      by_cases e : x = 1
      · exact .inr (by rw [e])
      · exact .inl (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5-x ≤ 3))
    have gap (x) : 2^(5-x) ≤ 4 ∨ 8 ≤ 2^(5-x) := by
      by_cases h : 5-x ≤ 2
      · exact .inl (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      · exact .inr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 5-x))
    have := pow a (by simp)
    have := pow b (by simp)
    have := gap a
    have := gap b
    rw [PM.area_cons,PM.area_cons] at area;omega
  have l : 4 ≤ (PM.area 5 (b::c::ks)+4).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have r : 4 ≤ (PM.area 5 (c::ks)+4).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have first := headCost a (b::c::ks)
  rw [area,show (2^5+4 : Nat).log2 = 5 by decide] at first
  have := headCost b (c::ks)
  have := headCost c ks
  have last := (baseFloor ks).2
  rw [tail,show floors 9 = 24 by decide] at last
  omega

theorem minimumHeader {ls : List Nat} (ok : Full ls) : 6 ≤ (describe ls).bytes.length := by
  have lo := floor37 ok
  rw [costHeader,← PM.occupancy ok.active,ok.filled] at lo
  rw [Description.bytes,pack_length,List.length_append,low_length]
  change _ ≤ (4+(putCounts (2^5) (distribution ls)).length+7)/8
  omega

end RCompress.Zstd.Huffman.Dyadic
