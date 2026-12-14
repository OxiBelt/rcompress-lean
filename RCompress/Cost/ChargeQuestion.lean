import RCompress.Formats.Container.PriceHint

namespace RCompress.Container.Access.Prefix
open Wire ByteGrammar

abbrev Query := Nat → Bytes → Option (Nat × Nat)

/-- Know the length of the remaining directory and a prefix of k
    bytes. Return both charge and exact stride. -/
def Solves (P : Row → Prop) (k : Nat) :=
  ∃ q : Query, ∀ r bs tail, Item r bs → P r →
    q (bs++tail).length ((bs++tail).take k) = some (r.charge,bs.length)

def Works (P : Row → Prop) (k : Nat) (g : ByteGrammar (Nat × Nat)) :=
  ∀ r bs, Item r bs → P r →
    ∃ pre rest, g.accepts (r.charge,bs.length) pre ∧ pre.length ≤ k ∧ bs = pre++rest

theorem enough {P : Row → Prop} {k n : Nat} {g : ByteGrammar (Nat × Nat)}
    (ok : Works P k g) (le : k ≤ n) : Solves P n := by
  refine ⟨fun _ sample => (g.run sample).map Prod.fst,?_⟩
  intro row bs tail item valid
  obtain ⟨pre,rest,read,len,rfl⟩ := ok row bs item valid
  dsimp only
  rw [List.append_assoc,List.take_append,List.take_of_length_le (Nat.le_trans len le),ByteGrammar.emit read]
  rfl

theorem conflict {P : Row → Prop} {k : Nat} {left right : Row} {xs ys : Bytes}
    (a : Item left xs) (b : Item right ys) (good : P left) (other : P right)
    (size : xs.length = ys.length) (same : xs.take k = ys.take k) (fee : left.charge ≠ right.charge) :
    ¬ Solves P k := by
  rintro ⟨q,answer⟩
  have one := answer _ _ [] a good
  have two := answer _ _ [] b other
  rw [List.append_nil,size,same] at one
  rw [List.append_nil] at two
  exact fee (Prod.mk.inj (Option.some.inj (one.symm.trans two))).1

theorem all : Works (fun _ => True) 38 hint := fun _ _ ok _ => hint_ok ok

end RCompress.Container.Access.Prefix
