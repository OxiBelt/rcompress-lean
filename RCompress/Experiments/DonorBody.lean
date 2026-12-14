import RCompress.Formats.Deflate.DonorPiece
import RCompress.Experiments.ChangeBook

namespace RCompress.Deflate.Variant.Donor.Test
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def digits := (List.range 14).map (fun i => Token.lit (UInt8.ofNat i))
def group := (List.replicate 20 digits).flatten ++ [.copy 1 257,.copy 1 258]
def input (m : Nat) := (List.replicate m group).flatten

theorem sums (m s : Nat) :
    histogram (input m) s =
      m * ((group.map Training.symbol).count s) + [256].count s := by
  simp only [histogram,Training.left,input,List.count_append,List.map_flatten,List.map_replicate,
    List.count_flatten]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.sum_cons,Nat.succ_mul];omega

theorem digits_eq : digits.map Training.symbol = List.range 14 := by decide +kernel

theorem group_eq : group.map Training.symbol =
    (List.replicate 20 (List.range 14)).flatten ++ [284,285] := by
  rw [group,List.map_append,List.map_flatten,List.map_replicate,digits_eq]
  have width : lengthSymbol 257 = 284 := by decide +kernel
  simp [Training.symbol,width,last_index.1]

theorem hits (m : Nat) {i : Nat} (lt : i < 14) : histogram (input m) i = m * 20 := by
  have count : (List.range 14).count i = 1 :=
    (by decide +kernel : ∀ j ∈ List.range 14, (List.range 14).count j = 1) _ (List.mem_range.mpr lt)
  rw [sums,group_eq,List.count_append,List.count_flatten,List.map_replicate,count]
  have total : (List.replicate 20 1).sum = 20 := by decide
  rw [total,List.count_cons_of_ne (by omega : 284 ≠ i),
    List.count_cons_of_ne (by omega : 285 ≠ i),List.count_cons_of_ne (by omega : 256 ≠ i)]
  simp

theorem ends (m : Nat) : histogram (input m) 284 = m ∧ histogram (input m) 285 = m := by
  have a : (group.map Training.symbol).count 284 = 1 := by rw [group_eq];decide +kernel
  have b : (group.map Training.symbol).count 285 = 1 := by rw [group_eq];decide +kernel
  simp [sums,a,b]

variable {x : Choice}

theorem possibilities (ok : Can steep x) :
    x.symbol < 14 ∨ ((x.symbol = 256 ∨ x.symbol = 284) ∧ x.split = false) := by
  by_cases lt : x.symbol < 14
  · exact Or.inl lt
  right
  have pos : 0 < width deep x.symbol := ok.2.1
  have endAt := ok.1
  have cases : width deep x.symbol = 0 ∨
      (width deep x.symbol = 15 ∧ (x.symbol = 256 ∨ x.symbol = 284)) := by
    have test : ∀ i ∈ List.range 285, i < 14 ∨ width deep i = 0 ∨
        (width deep i = 15 ∧ (i = 256 ∨ i = 284)) := by decide +kernel
    exact (test _ (List.mem_range.mpr endAt)).resolve_left lt
  obtain ⟨value,atEnd⟩ := cases.resolve_left (Nat.ne_of_gt pos)
  have cap : width deep x.symbol+x.split.toNat ≤ 15 := ok.2.2.1
  refine ⟨atEnd,?_⟩
  cases h : x.split
  · rfl
  · rw [h,value] at cap;contradiction

theorem in_group {m : Nat} {t : Token} (h : t ∈ input m) :
    ∃ w, Event steep.ll steep.dd (some t) w := by
  obtain ⟨l,mem,atL⟩ := List.mem_flatten.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  rcases List.mem_append.mp atL with ds | cp
  · obtain ⟨l,mem,hit⟩ := List.mem_flatten.mp ds
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp hit
    have all : ∀ j ∈ List.range 14, 0 < width deep (UInt8.ofNat j).toNat := by decide +kernel
    exact ⟨_,encoding.mpr (Or.inl ⟨all i inRange,rfl⟩)⟩
  · have hit : steep.dd.active (Band.find 1 offsets) := by
      change 0 < width [1] (Band.find 1 offsets)
      decide +kernel
    have active : steep.ll.active 284 := deep_ok.1.2.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cp
    rcases cp with rfl|rfl
    · have leaf : lengthSymbol 257 = 284 := by decide +kernel
      exact ⟨_,encoding.mpr (Or.inl ⟨⟨by decide,by decide,by decide,by decide,leaf.symm ▸ active,hit⟩,rfl⟩)⟩
    · exact ⟨_,encoding.mpr (Or.inr ⟨_,rfl,⟨by decide,by decide,active,hit⟩,rfl⟩)⟩

theorem present (m : Nat) : ∃ bs, Events steep.ll steep.dd (input m) bs := by
  have ok : ∀ t ∈ input m, ∃ w, Event steep.ll steep.dd (some t) w := fun _ => in_group
  generalize input m = ts at *
  induction ts with
  | nil => exact ⟨_,.endCode (encoding.mpr (Or.inl ⟨deep_ok.1.2.1.1,rfl⟩))⟩
  | cons t ts ih =>
    obtain ⟨⟨w,one⟩,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨bs,tail⟩ := ih rest
    exact ⟨_,.next one tail⟩

theorem restricted {m : Nat} (pos : 0 < m) (ok : Can steep x) (keep : permits (input m) x) :
    x.symbol < 14 ∧ x.split = true := by
  rcases possibilities ok with lt | ⟨eq,no⟩
  · refine ⟨lt,?_⟩
    rcases keep with yes | absent
    · exact yes
    · have z : histogram (input m) x.symbol = 0 := List.count_eq_zero.mpr absent
      rw [hits _ lt] at z
      omega
  · rcases eq with eq|eq
    · have := ok.2.2.2 eq
      simp [no] at this
    · have z : histogram (input m) x.symbol = 0 :=
        List.count_eq_zero.mpr (keep.resolve_left (by simp [no]))
      rw [eq,(ends m).1] at z
      omega

theorem loss {m : Nat} (pos : 0 < m) {bs : Bits} (source : Events steep.ll steep.dd (input m) bs)
    (ok : Can steep x) (keep : permits (input m) x) :
    bs.length + m * 2 ≤
      (body (revise deep_ok.1 ok).ll (revise deep_ok.1 ok).dd (input m)).length := by
  obtain ⟨low,split⟩ := restricted pos ok keep
  have w : extension steep = 15 := by decide +kernel
  rw [initial deep_ok.1 source,predicted deep_ok.1 ok source keep,price,hits _ low,(ends m).2,w]
  have le : 2 ≤ allotted steep x := by
    have := ok.2.1
    rw [allotted,split,Bool.toNat_true];omega
  have := Nat.mul_le_mul_left m le
  omega

theorem attain (m : Nat) {bs : Bits} (source : Events steep.ll steep.dd (input m) bs) :
    (body (revise deep_ok.1 deep_ok.2.2).ll (revise deep_ok.1 deep_ok.2.2).dd (input m)).length =
      bs.length + m * 2 := by
  have w : extension steep = 15 := by decide +kernel
  have u : allotted steep ⟨0,true⟩ = 2 := by decide +kernel
  rw [initial deep_ok.1 source,predicted deep_ok.1 deep_ok.2.2 source (Or.inl rfl),
    price,hits _ (show (Choice.mk 0 true).symbol < 14 by decide),(ends m).2,w,u]
  omega

end RCompress.Deflate.Variant.Donor.Test
