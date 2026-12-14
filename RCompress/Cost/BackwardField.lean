import RCompress.Core.ReverseSize

namespace RCompress.Wire.Varint.Tiny
variable {x n : Nat} {xs : Bytes}

theorem limited (pos : 0 < x) (small : x < 128) (xs : Bytes) :
    lengthAt x (xs.take 9) = lengthAt x xs := by
  apply Option.ext
  intro k
  rw [reverse_iff pos small,reverse_iff pos small]
  constructor
  · rintro ⟨bs,r,ok,rfl,eq⟩
    exact ⟨_,r++xs.drop 9,ok,rfl,by rw [← List.append_assoc,← eq,List.take_append_drop]⟩
  · rintro ⟨bs,r,ok,rfl,rfl⟩
    have len : bs.reverse.length ≤ 9 := by rw [List.length_reverse];exact ok.2
    exact ⟨_,_,ok,rfl,by rw [List.take_append,List.take_of_length_le len]⟩

theorem promised (pos : 0 < x) (small : x < 128)
    (hit : lengthAt x xs = some n) :
    lengthAt x (xs.take 8++[high x]) = some n := by
  obtain ⟨bs,r,ok,rfl,rfl⟩ := (reverse_iff pos small).mp hit
  rw [reverse_iff pos small]
  by_cases fits : bs.reverse.length ≤ 8
  · refine ⟨bs,r.take (8-bs.reverse.length)++[high x],ok,rfl,?_⟩
    rw [List.take_append,List.take_of_length_le fits,List.append_assoc]
  · rw [List.length_reverse] at fits
    have cap := ok.2
    refine ⟨bs,[],ok,rfl,?_⟩
    rcases (types small).mp ok.1 with rfl|⟨j,rfl⟩
    · simp at fits
    · simp only [List.length_cons,List.length_append,List.length_replicate,
        List.length_nil] at fits cap
      have eq : j = 7 := by omega
      subst j
      simp

theorem same (pos : 0 < x) (small : x < 128) {a b r s : Bytes}
    (one : field.accepts x a) (two : field.accepts x b)
    (eq : a.reverse++r = b.reverse++s) : a = b ∧ r = s := by
  have left := (reverse_iff pos small (xs := a.reverse++r) (n := a.length)).mpr
    ⟨a,r,one,rfl,rfl⟩
  have right := (reverse_iff pos small (xs := b.reverse++s) (n := b.length)).mpr
    ⟨b,s,two,rfl,rfl⟩
  rw [eq,right] at left
  have len := Option.some.inj left
  have head := congrArg (List.take a.reverse.length) eq
  rw [List.take_left,show a.reverse.length = b.reverse.length by simp [len],List.take_left] at head
  have body := List.reverse_inj.mp head
  subst b
  exact ⟨rfl,List.append_cancel_left eq⟩

theorem zero_counterexample :
    field.accepts 0 [0] ∧ field.accepts 0 [128,0] ∧
      [0].reverse++[128] = ([128,0].reverse : Bytes) := by
  exact ⟨⟨.stop 0 (by decide),by decide⟩,⟨.more 128 (by decide) (.stop 0 (by decide)),by decide⟩,rfl⟩

end RCompress.Wire.Varint.Tiny
