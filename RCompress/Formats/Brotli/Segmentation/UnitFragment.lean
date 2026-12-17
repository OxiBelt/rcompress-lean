import RCompress.Formats.Brotli.Segmentation.LastLeader

namespace RCompress.Brotli.Segment

namespace Lane

def amount (op : Rewrite) (xs : Bytes) := op.unit (xs.headD 0)

structure Piece (op : Rewrite) (p rest : Bytes) : Prop where
  size : isolated op p
  final : p.length < amount op p → rest = []

theorem decompose (op : Rewrite) {xs : Bytes} (ne : xs ≠ []) :
    ∃ p rest : Bytes, xs = p++rest ∧ Piece op p rest ∧ rest.length < xs.length := by
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil ne
  have lo := op.unit_bounds b
  let p := (b::bs).take (op.unit b)
  let r := (b::bs).drop (op.unit b)
  have first : p ≠ [] ∧ p.headD 0 = b := by
    unfold p
    generalize op.unit b = k at *
    cases k with
    | zero => omega
    | succ k => simp
  refine ⟨p,r,(List.take_append_drop ..).symm,⟨⟨first.1,?_⟩,?_⟩,?_⟩
  · rw [first.2]
    exact List.length_take_le ..
  · rw [amount,first.2]
    unfold p r
    rw [List.length_take]
    intro h
    exact List.drop_eq_nil_of_le (by omega)
  · unfold r;rw [List.length_drop,List.length_cons];omega

theorem Piece.slice {op : Rewrite} {p rest : Bytes} (h : Piece op p rest) :
    (p++rest).take (amount op (p++rest)) = p ∧
    (p++rest).drop (amount op (p++rest)) = rest := by
  have eq : amount op (p++rest) = amount op p := by
    cases p with
    | nil => exact (h.size.1 rfl).elim
    | cons => rfl
  rw [eq]
  have le : p.length ≤ amount op p := h.size.2
  by_cases full : p.length = amount op p
  · rw [← full];simp
  · have e := h.final (by omega)
    rw [e,List.append_nil,List.take_of_length_le le,List.drop_eq_nil_of_le le]
    exact ⟨rfl,rfl⟩

def walk (op : Rewrite) (every first : Bool) (xs : Bytes) :=
  if first || every then applyUnits op every xs else xs

def emit (op : Rewrite) (every first : Bool) (p : Bytes) :=
  if (first || every) && decide (p.length = amount op p) then change op p else p

@[simp] theorem emitLength (op : Rewrite) (every first : Bool) (p : Bytes) :
    (emit op every first p).length = p.length := by
  rw [emit];split <;> simp [change_length]

theorem Piece.execute {op : Rewrite} {p rest : Bytes} (ok : Piece op p rest)
    (every first : Bool) :
    walk op every first (p++rest) = emit op every first p ++ walk op every false rest := by
  have live : p++rest ≠ [] := by simp [ok.size.1]
  have q : amount op (p++rest) = amount op p := by
    cases p with
    | nil => exact (ok.size.1 rfl).elim
    | cons => rfl
  have le : p.length ≤ amount op p := ok.size.2
  by_cases h : (first || every) = true
  · rw [walk,ite_eq_left h,applyUnits,ite_eq_right live]
    have cut := ok.slice
    rw [q] at cut
    have eq : op.unit ((p++rest).headD 0) = amount op p := q
    simp only [eq,cut.1,cut.2,emit,walk,h,Bool.true_and,
      decide_eq_true_eq,Bool.false_or]
    split
    · rfl
    next ne =>
      rw [ok.final (by omega)]
      cases every <;> simp [applyUnits]
  · cases every <;> cases first <;> simp [walk,emit] at h ⊢

end Lane

end RCompress.Brotli.Segment
