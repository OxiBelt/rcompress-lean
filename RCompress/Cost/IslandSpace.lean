import RCompress.Cost.IslandWork
import RCompress.Cost.WidthFloor

namespace RCompress.Deflate.Dynamic.Island
open Wire PrefixCode

theorem apart {a : Alphabet} {prev : Option Nat} {xs : List Nat} {bs : Bits}
    {i j : Nat} (walk : Widths a prev xs bs) (early : 256 ≤ i) (gap : i+24 ≤ j)
    (left : 0 < width xs i) (right : 0 < width xs j) :
    26 ≤ bs.length := by
  obtain ⟨pre,first,v,n,part,tail,last,front,run,endAt,before,within,eq,size⟩ := locate walk left
  have cap := length front
  obtain ⟨small,tight,one⟩ := (capacity run).2 left
  have low : 16 ≤ first.length := by omega
  have pos : 0 < width tail (j-(pre.length+n)) := by
    rw [eq,width,List.getElem?_append_right (by rw [List.length_append,List.length_replicate];omega),
      List.length_append,List.length_replicate] at right
    exact right
  have final := ending endAt pos
  rw [size,List.length_append,List.length_append]
  by_cases enough : 26 ≤ first.length+part.length+last.length
  · exact enough
  have zero : (last.length-1)/8 = 0 := Nat.div_eq_of_lt (by omega)
  rw [zero] at final
  omega

theorem extent {ws : List Nat} {i : Nat} (positive : 0 < width ws i) : i < ws.length := by
  by_cases bigger : ws.length ≤ i
  · rw [width,List.getElem?_eq_none bigger] at positive;contradiction
  · omega

theorem origin {ws : List Nat} {i : Nat} (h : 0 < width ws i) : width ws i ∈ ws := by
  rw [width,List.getElem?_eq_getElem (extent h),Option.getD_some]
  exact List.getElem_mem ..

theorem oneField {m : Metadata} {xs : List Nat} {code : Bits}
    (path : Widths m.alphabet none xs code) (one : 1 ∈ xs) : 18 ≤ m.fields.length := by
  have live := (declared (m := m) path (by simp) 1 one (by decide)).2
  change 0 < width (scatter m.fields) 1 at live
  rw [width,scatter,List.getElem?_map,List.getElem?_range (by decide),Option.map_some,
    Option.getD_some,show permutation.idxOf 1 = 17 from by decide +kernel] at live
  by_cases low : m.fields.length ≤ 17
  · rw [List.getElem?_eq_none low] at live;contradiction
  · omega

theorem price {b : Books} {hdr : Bits} (h : HeaderSpec .complete b hdr) {k : Nat}
    (large : 280 ≤ k) (used : 0 < width b.literals k)
    (one : 1 ∈ b.literals++b.distances) :
    94 ≤ hdr.length := by
  cases h with
  | @trees m head code desc l d path legal =>
    obtain ⟨v,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at v
    have endAt : 0 < width (b.literals++b.distances) 256 := by
      rw [width,List.getElem?_append_left (by omega)];exact legal.1
    have term : 0 < width (b.literals++b.distances) k := by
      rw [width,List.getElem?_append_left (extent used)];exact used
    have space := apart path (Nat.le_refl 256) large endAt term
    have fields := oneField (m := m) path one
    rw [List.length_append,meta_size];omega

theorem high {b : Books} {hdr : Bits} (h : HeaderSpec .complete b hdr) {k : Nat}
    (large : 280 ≤ k) (short : width b.literals k = 1) :
    94 ≤ hdr.length := by
  have used : 0 < width b.literals k := by omega
  exact price h large used (List.mem_append_left _ (short ▸ origin used))

end RCompress.Deflate.Dynamic.Island
