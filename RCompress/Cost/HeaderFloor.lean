import RCompress.Cost.WidthFloor

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode

theorem offsetFloor {m : Metadata} {d : Nat} (pos : 0 < d)
    (ok : d < 16 ∧ m.alphabet.active d) :
    5 ≤ m.fields.length ∧ 23 ≤ 3*m.fields.length+d ∧ 20 ≤ 2*d+m.fields.length := by
  have order : (List.range 16).all (fun i => decide (0 < i →
      5 ≤ permutation.idxOf i+1 ∧ 23 ≤ 3*(permutation.idxOf i+1)+i ∧
      20 ≤ 2*i+(permutation.idxOf i+1))) = true := by decide +kernel
  have cmp := of_decide_eq_true
    (List.all_eq_true.mp order d (List.mem_range.mpr ok.1)) pos
  have live : 0 < width (scatter m.fields) d := ok.2
  rw [width,scatter,List.getElem?_map,List.getElem?_range (by omega),Option.map_some,
    Option.getD_some] at live
  by_cases less : permutation.idxOf d < m.fields.length
  · omega
  · rw [List.getElem?_eq_none (by omega)] at live;contradiction

theorem fieldRequirements {r : Rule} {b : Books} {m : Metadata} {code : Bits}
    (l : 257 ≤ b.literals.length) (d : 1 ≤ b.distances.length)
    (path : Widths m.alphabet none (b.literals++b.distances) code)
    (legal : Legal r b.literals b.distances) :
    18 ≤ code.length ∧ 5 ≤ m.fields.length ∧
      23 ≤ 3*m.fields.length+width b.literals 256 ∧
      20 ≤ 2*width b.literals 256+m.fields.length := by
  have one := legal.1
  have loc : width (b.literals++b.distances) 256 = width b.literals 256 := by
    rw [width,List.getElem?_append_left (by omega)];rfl
  have floor := paid path (i := 256) (by rwa [loc]) (by rw [List.length_append];omega)
  have mem : width b.literals 256 ∈ b.literals++b.distances := by
    rw [width,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact List.mem_append_left _ (List.getElem_mem ..)
  have height := offsetFloor (m := m) one (declared path (by simp) _ mem one)
  exact ⟨by omega,height⟩

theorem HeaderSpec.minimum {r : Rule} {b : Books} {bs : Bits} (h : HeaderSpec r b bs) :
    47 ≤ bs.length ∧ 55 ≤ bs.length+(b.ll.word 256).length ∧
    (bs.length+(b.ll.word 256).length = 55 → bs.length = 47 ∧ (b.ll.word 256).length = 8) := by
  cases h with
  | @trees m head code desc l d path legal =>
    obtain ⟨v,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at v
    have h := fieldRequirements (b := b) (by omega) (by omega) path legal
    have size : (b.ll.word 256).length = width b.literals 256 := book_size ..
    rw [List.length_append,meta_size,size];omega

theorem bodyFloor {ll dd : Alphabet} {ts : List LZ.Token} {data : Bits}
    (code : BodySpec ll dd ts data) : (ll.word 256).length+ts.length ≤ data.length := by
  induction code with
  | endCode item => rw [(item_encoding.mp item).2];exact Nat.le_refl _
  | next head _ ih =>
    obtain ⟨live,rfl⟩ := item_encoding.mp head
    have := emit_pos live
    rw [List.length_append,List.length_cons];omega

theorem floor {r : Rule} {b : Books} {bs data : Bits} {ts : List LZ.Token}
    (h : HeaderSpec r b bs) (code : BodySpec b.ll b.dd ts data) :
    58+ts.length ≤ 3+bs.length+data.length := by
  have low := h.minimum.2.1
  have := bodyFloor code;omega

end RCompress.Deflate.Dynamic
