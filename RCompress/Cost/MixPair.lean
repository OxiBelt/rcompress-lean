import RCompress.Cost.IslandSpace
import RCompress.Cost.MixLower

namespace RCompress.Deflate.Screen
open RCompress.Deflate.Dynamic Describe PrefixCode Wire

theorem twoDeep {ws : List Nat} {i : Nat} (low : i < 256)
    (left : 2 ≤ width ws i) (right : 2 ≤ width ws 256) :
    2 ≤ ws.countP deeper := by
  have a : 1 < width (ws.take 256) i := by
    rw [width,List.getElem?_take,ite_eq_left low];exact left
  have c : 1 < width (ws.drop 256) 0 := by
    rw [width,List.getElem?_drop];exact right
  have x : 0 < (ws.take 256).countP deeper :=
    List.countP_pos_iff.mpr ⟨_,Island.origin (Nat.lt_trans (by decide) a),decide_eq_true a⟩
  have y : 0 < (ws.drop 256).countP deeper :=
    List.countP_pos_iff.mpr ⟨_,Island.origin (Nat.lt_trans (by decide) c),decide_eq_true c⟩
  rw [← List.take_append_drop 256 ws,List.countP_append];omega

theorem half {ws : List Nat} {i j : Nat} (fit : Fits ws 15)
    (a : i < 256) (b : 257 ≤ j)
    (lit : 0 < width ws i) (stop : 0 < width ws 256)
    (length : width ws j = 1) : 2 ≤ width ws i ∧ 2 ≤ width ws 256 := by
  have l := Island.extent lit
  have e := Island.extent stop
  have r := Island.extent (by omega : 0 < width ws j)
  have ne : [i,256,j].Nodup := by simp;omega
  have sum := portion fit ne (by simp [l,e,r])
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,length,
    show scaledUnit 15 1 = 16384 from rfl] at sum
  have test (u v : Nat) (pu : 0 < u) (pv : 0 < v)
      (cost : scaledUnit 15 u + scaledUnit 15 v ≤ 16384) : 2 ≤ u := by
    by_cases hit : u = 1
    · rw [hit,show scaledUnit 15 1 = 16384 from rfl,scaledUnit,ite_eq_right (by omega)] at cost
      have := Nat.two_pow_pos (15-v);omega
    · omega
  exact ⟨test _ _ lit stop (by omega),test _ _ stop lit (by omega)⟩

theorem observed {ws : List Nat} {i : Nat} (eq : width ws i = 1) :
    1 ∈ ws ∧ 0 < ws.countP unit := by
  have mem : 1 ∈ ws := eq ▸ Island.origin (by omega : 0 < width ws i)
  exact ⟨mem,List.countP_pos_iff.mpr ⟨1,mem,rfl⟩⟩

theorem pair {b : Books} {hdr : Bits} {i j k : Nat}
    (ok : HeaderSpec .complete b hdr) (lit : 0 < width b.literals i)
    (low : i < 256) (big : 257 ≤ j) (a : width b.literals j = 1)
    (c : width b.distances k = 1) :
    2 ≤ width b.literals i ∧ 2 ≤ width b.literals 256 ∧
      92 ≤ hdr.length ∧ (280 ≤ j → 100 ≤ hdr.length) := by
  cases ok with
  | @trees m head code desc l d path legal =>
    obtain ⟨v,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at v
    obtain ⟨large,endAt⟩ := half b.left low big lit legal.1 a
    have ones := observed a
    have offset := observed c
    have left : 2 ≤ (b.literals++b.distances).countP unit := by rw [List.countP_append];omega
    have right : 2 ≤ (b.literals++b.distances).countP deeper := by
      rw [List.countP_append];exact Nat.le_trans (twoDeep low large endAt) (Nat.le_add_right ..)
    have loc : 0 < width (b.literals++b.distances) 256 := by
      rw [width,List.getElem?_append_left (by omega)];exact legal.1
    have short : 1 ∈ b.literals++b.distances := List.mem_append_left _ ones.1
    have direct := declared (m := m) path (by simp) 1 short (by decide)
    have long := declared (m := m) path (by simp) _ (List.mem_append_left _
      (Island.origin legal.1)) legal.1
    have fee := work (m := m) path left right _ endAt long.1 long.2 direct.2 loc
    have cap := Island.oneField (m := m) path short
    have n := Island.extent (by omega : 0 < width b.literals j)
    rw [List.length_append] at fee
    rw [List.length_append,meta_size];omega

end RCompress.Deflate.Screen
