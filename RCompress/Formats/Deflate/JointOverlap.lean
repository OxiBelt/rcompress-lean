import RCompress.Formats.Deflate.JointScanBound

namespace RCompress.Deflate.JointFixed.Buckets

def visible (w : Nat) (q : Bank) (d : Nat) : Bool :=
  match q[farKey w]? with
  | some (some e) => decide (w ≤ d ∨ extra d < extra e)
  | _ => true

def trim (w : Nat) (q : Bank) :=
  (q.toList.filterMap id).filter (visible w q)

variable {w d e : Nat} {q : Bank} {ds : List Nat}

theorem read_iff : d ∈ q.toList.filterMap id ↔ ∃ i : Nat, q[i]? = some (some d) := by
  constructor
  · intro hit
    obtain ⟨k,mem,eq⟩ := List.mem_filterMap.mp hit
    change k = some d at eq
    subst k
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨i,by rwa [Array.getElem?_toList] at found⟩
  · rintro ⟨i,found⟩
    exact List.mem_filterMap.mpr ⟨_,List.mem_iff_getElem?.mpr
      ⟨i,by rw [Array.getElem?_toList];exact found⟩,rfl⟩

theorem sound_trim (ok : Valid w ds q) (hit : d ∈ trim w q) : d ∈ ds := by
  obtain ⟨i,found⟩ := read_iff.mp (List.mem_filter.mp hit).1
  exact (ok.inside i d found).1

theorem covered (ok : Valid w ds q) (hit : d ∈ q.toList.filterMap id) :
    ∃ y ∈ trim w q, Covers w y d := by
  by_cases seen : visible w q d
  · exact ⟨d,List.mem_filter.mpr ⟨hit,seen⟩,.refl ..⟩
  rw [visible] at seen
  split at seen
  next far =>
    rename_i e
    have live := (ok.inside _ _ far).2
    have classified := split live
    rw [decide_eq_true_eq] at seen
    have high : w ≤ e := by omega
    obtain ⟨i,found⟩ := read_iff.mp hit
    have src := (ok.inside _ _ found).2
    refine ⟨e,List.mem_filter.mpr ⟨read_iff.mpr ⟨_,far⟩,?_⟩,?_,?_⟩
    · simp [visible,far,high]
    · rw [extra_eq live.1 live.2.1,extra_eq src.1 src.2.1];omega
    · omega
  next => contradiction

end RCompress.Deflate.JointFixed.Buckets

namespace RCompress.Deflate.JointFixed.Buckets

variable {w d e : Nat} {q : Bank} {ds : List Nat}

theorem selected (ok : Valid w ds q) (mem : d ∈ trim w q) :
    0 < d ∧ d ≤ 32768 ∧ q[index w d]? = some (some d) := by
  obtain ⟨i,yes⟩ := read_iff.mp (List.mem_filter.mp mem).1
  obtain ⟨_,lo,hi,eq⟩ := ok.inside i d yes
  exact ⟨lo,hi,by rwa [eq]⟩

theorem minimal (ok : Valid w ds q) (a : d ∈ trim w q) (b : e ∈ trim w q) (le : Covers w d e) :
    d = e := by
  obtain ⟨p1,l1,x⟩ := selected ok a
  obtain ⟨p2,l2,y⟩ := selected ok b
  have value := le.1
  have first := le.2
  rw [extra_eq p1 l1,extra_eq p2 l2] at value
  have tie : index w d = index w e := by
    by_cases far : w ≤ d
    · have endKey : index w d = farKey w := by rw [index,ite_eq_right (by omega)]
      have other := (List.mem_filter.mp b).2
      rw [endKey] at x
      rw [visible,x] at other
      have choice : w ≤ e ∨ extra e < extra d := of_decide_eq_true other
      rw [endKey,index,ite_eq_right (by omega)]
    · have small : e ≤ d := by omega
      have lower := mono p2 small l1
      rw [extra_eq p2 l2,extra_eq p1 l1] at lower
      rw [index,index,ite_eq_left (by omega : d < w),ite_eq_left (by omega : e < w)]
      omega
  rw [tie,y] at x
  cases x;rfl

theorem all (ok : Valid w ds q) (hit : d ∈ ds) :
    ∃ e ∈ trim w q, Covers w e d := by
  obtain ⟨x,found,le⟩ := ok.complete d hit
  obtain ⟨y,there,low⟩ := covered ok (read_iff.mpr ⟨_,found⟩)
  exact ⟨_,there,low.trans le⟩

end RCompress.Deflate.JointFixed.Buckets

namespace RCompress.Deflate.JointFixed.Buckets

def prices (w : Nat) (ds : List Nat) := ds.map (fun d => (distance d,min w d))

def Efficient (w : Nat) (ds : List Nat) (x : Nat × Nat) :=
  x ∈ prices w ds ∧ ∀ y ∈ prices w ds, y.1 ≤ x.1 → x.2 ≤ y.2 → y = x

theorem efficient {w : Nat} {q : Bank} {ds : List Nat} {x : Nat × Nat}
    (ok : Valid w ds q) :
    x ∈ prices w (trim w q) ↔ Efficient w ds x := by
  constructor
  · rintro hit
    obtain ⟨d,member,rfl⟩ := List.mem_map.mp hit
    refine ⟨List.mem_map.mpr ⟨_,sound_trim ok member,rfl⟩,?_⟩
    intro y h
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    intro cheaper larger
    have low : Covers w e d := ⟨cheaper,larger⟩
    obtain ⟨z,stored,le⟩ := all ok mem
    have eq := minimal ok stored member (le.trans low)
    subst z
    exact Prod.ext (Nat.le_antisymm low.1 le.1) (Nat.le_antisymm le.2 low.2)
  · rintro ⟨hit,rule⟩
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨e,there,le⟩ := all ok mem
    have seen : (distance e,min w e) ∈ prices w ds :=
      List.mem_map.mpr ⟨e,sound_trim ok there,rfl⟩
    exact List.mem_map.mpr ⟨e,there,rule _ seen le.1 le.2⟩

end RCompress.Deflate.JointFixed.Buckets
