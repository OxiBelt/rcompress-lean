import RCompress.Cost.ContentWidth

namespace RCompress.Container.Access
open Wire ByteGrammar

def unitCharge (raw : Nat) : ByteGrammar Nat := do
  let code ← u8
  if code = 0 then pure raw else Varint.field

theorem unitPrefix {bytes : Bytes} {c : Codec} (ok : Codec.parser.accepts c bytes) (raw : Nat) :
    ∃ a b, (unitCharge raw).accepts (c.count.getD raw) a ∧ a.length ≤ 10 ∧ bytes = a++b := by
  obtain ⟨code,pre,data,head,body,rfl⟩ := ok
  have one : pre.length = 1 := by rw [head.2];rfl
  unfold Codec.body at body
  split at body
  next zero =>
    obtain ⟨rfl,rfl⟩ := body
    exact ⟨pre,[],finish head (by rw [ite_eq_left zero];exact pure_ok _),by omega,rfl⟩
  next active =>
    have take {n : Nat} {field : Bytes} (ok : Varint.field.accepts n field) :
        (unitCharge raw).accepts n (pre++field) ∧ (pre++field).length ≤ 10 := by
      have := Varint.bound ok
      exact ⟨compose head (by rw [ite_eq_right active];exact ok),
        by rw [List.length_append];omega⟩
    split at body
    · obtain ⟨_,h,rfl⟩ := bind_pure.mp body
      exact ⟨_,[],(take h).1,(take h).2,(List.append_nil _).symm⟩
    split at body
    · obtain ⟨_,h,rfl⟩ := bind_pure.mp body
      exact ⟨_,[],(take h).1,(take h).2,(List.append_nil _).symm⟩
    split at body
    next =>
      obtain ⟨_,_,rest,h,more,rfl⟩ := body
      obtain ⟨_,_,rfl⟩ := bind_pure.mp more
      exact ⟨_,rest,(take h).1,(take h).2,(List.append_assoc ..).symm⟩
    next => contradiction

end RCompress.Container.Access
