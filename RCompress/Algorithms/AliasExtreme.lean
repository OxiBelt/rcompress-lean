import RCompress.Formats.Deflate.AliasTag

namespace RCompress.Deflate.Variant
open LZ Wire RCompress.Deflate.Dynamic

namespace Tag
variable {ts : List Token} {bs : Bits} {b : Books} {k : Nat}

theorem uniform (input : Events b.ll b.dd ts bs) (active : 0 < extension b) :
    Tag b ts (Learn.wire b true ts) (count258 ts) ∧ Ready b.ll b.dd (Learn.sample true ts) := by
  induction input with
  | endCode stop =>
    cases stop with
    | normal item =>
      obtain ⟨_,rfl⟩ := item_encoding.mp item
      exact ⟨.stop item,⟨(item_encoding.mp item).1,by simp [Learn.sample]⟩⟩
  | @next t ts a z one _ ih =>
    by_cases last : ∃ d, t = .copy d 258
    · obtain ⟨d,rfl⟩ := last
      have valid := (extra_iff ..).mpr ⟨(choices.mp one).1,active⟩
      exact ⟨.extra valid ih.1,ready_cons.mpr ⟨(Learn.proxy ..).1.mpr valid,ih.2⟩⟩
    · obtain ⟨ok,rfl⟩ : permitted b.ll b.dd (some t) ∧ a = emit b.ll b.dd (some t) := by
        rcases encoding.mp one with first|⟨_,eq,_⟩
        · exact first
        · exact False.elim (last ⟨_,Option.some.inj eq⟩)
      have same : Learn.mapToken true t = t ∧
          Learn.encodeOne b true t = emit b.ll b.dd (some t) ∧ count258 (t::ts) = count258 ts := by
        cases t with
        | lit => exact ⟨rfl,rfl,rfl⟩
        | copy d n =>
          have ne : n ≠ 258 := fun eq => last ⟨_,by rw [eq]⟩
          simp [Learn.mapToken,Learn.encodeOne,ne,count258]
      rw [Learn.wire,same.2.1,same.2.2]
      exact ⟨.regular (item_encoding.mpr ⟨ok,rfl⟩) ih.1,
        ready_cons.mpr ⟨by rw [same.1];exact ok,ih.2⟩⟩

theorem all_cheaper (tag : Tag b ts bs k) (live : 0 < extension b)
    (low : extension b+5 ≤ ordinary b) :
    (Learn.wire b true ts).length ≤ bs.length := by
  have src := tagged.mpr ⟨_,tag⟩
  have target := (uniform src live).1.length
  have gap := Nat.mul_le_mul_left (count258 ts-k) low
  rw [Nat.sub_mul,Nat.sub_mul] at gap
  have left := Nat.mul_le_mul_right (extension b+5) tag.conditions.1
  have right := Nat.mul_le_mul_right (ordinary b) tag.conditions.1
  have eq := tag.length
  omega

theorem strict_cheaper (tag : Tag b ts bs k) (used : 0 < k)
    (low : ordinary b < extension b+5) :
    (body b.ll b.dd ts).length < bs.length := by
  have eq := tag.length
  have := Nat.mul_lt_mul_of_pos_left low used
  omega

end Tag
end RCompress.Deflate.Variant
