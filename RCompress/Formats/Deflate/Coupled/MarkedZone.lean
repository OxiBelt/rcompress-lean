import RCompress.Formats.Deflate.Coupled.CapacityCases
import RCompress.Formats.Deflate.Coupled.GapGeometry

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

def Region (i : Nat) := i ≤ 14 ∨ (103 ≤ i ∧ i ≤ 152) ∨ 241 ≤ i

instance (i : Nat) : Decidable (Region i) := by unfold Region;infer_instance

theorem place {a b c q i after : Nat} (lt : i < 256) (two : a+b+c = 2)
    (small : q ≤ 25) (cover : i-138*a+(256-i-1-138*b)+(after-138*c)+2 ≤ q)
    (reserved : q ≤ 16+after) : Region i := by
  unfold Region
  have last : c = 0 := by omega
  by_cases first : a = 0
  · omega
  by_cases middle : b = 0 <;> omega

variable {ll dd : List Nat} {i j k : Nat} {s : Totals}

theorem reserve (cover : Cover 0 (ll++dd) s j) (many : 2 ≤ s.direct)
    (bounds : Bounds s j k) (full : k = 8 → Floor.support dd = 0 ∨ 8 ≤ Floor.support dd)
    (trailing : Floor.support dd = 0 → 0 < s.zeros ∨ 3 ≤ s.longs)
    (len : 257 ≤ ll.length) (tail : 1 ≤ dd.length) (endCode : 0 < width ll 256) :
    quota s j ≤ 16+((ll++dd).length-256-1) := by
  have lng := bounds.1
  rw [List.length_append]
  have bound : Floor.support dd ≤ dd.length := List.countP_le_length
  rcases bounds.2.2 many with low|⟨h,z,size⟩|⟨h,z,size⟩
  · omega
  · have := full h
    omega
  · by_cases extra : 258 < ll.length+dd.length
    · omega
    have empty : Floor.support dd = 0 := by have := full h;omega
    have last : dd[0]? = some 0 := by
      have nz : 0 < dd.length := tail
      have e := List.countP_eq_zero.mp empty dd[0] (List.getElem_mem ..)
      simp only [decide_eq_true_eq] at e
      rw [List.getElem?_eq_getElem nz,show dd[0] = 0 by omega]
    have stop : 0 < width (ll++dd) 256 := by
      rw [width,List.getElem?_append_left (by omega)];exact endCode
    have after : width (ll++dd) (256+1) = 0 := by
      rw [width,List.getElem?_append_right (by omega),show 256+1-ll.length = 0 by omega,last]
      rfl
    have := terminal cover stop after (by rw [List.length_append];omega)
    omega

theorem zone (cover : Cover 0 (ll++dd) s j) (bounds : Bounds s j k)
    (keep : quota s j ≤ 16+((ll++dd).length-256-1))
    (lt : i < 256) (lit : 0 < width ll i) (endCode : 0 < width ll 256) : Region i := by
  have one : 0 < width (ll++dd) i := by
    rw [width,List.getElem?_append_left (width_pos lit)];exact lit
  have two : 0 < width (ll++dd) 256 := by
    rw [width,List.getElem?_append_left (width_pos endCode)];exact endCode
  obtain ⟨a,b,c,eq,le⟩ := cuts cover one two lt
  exact place lt (eq.trans bounds.1) bounds.2.1 le keep

end RCompress.Deflate.Coupled.Band
