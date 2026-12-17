import RCompress.Formats.Brotli.Segmentation.UnitFragment

namespace RCompress.Brotli.Segment

namespace Lane

/-- A declarative witness for one scalar output byte: split the
    original word at its unique owning piece, retaining both sides. -/
theorem describes (op : Rewrite) (every first : Bool) (xs : Bytes) (i : Nat)
    (live : i < xs.length) :
    ∃ pre p rest : Bytes, xs = pre ++ (p++rest) ∧ Piece op p rest ∧
      Owns (flags op 0 xs) i pre.length ∧ i < pre.length+p.length ∧
      (walk op every first xs)[i]? =
        (emit op every (first && decide (pre.length = 0)) p)[i-pre.length]? := by
  have ne : xs ≠ [] := fun e => by rw [e] at live;contradiction
  obtain ⟨a,tail,eq,ok,lt⟩ := decompose op ne
  have pos : 0 < a.length := List.length_pos_iff.mpr ok.size.1
  rw [eq] at live ⊢
  rw [List.length_append] at live
  rw [framed ok.size ok.final,ok.execute]
  by_cases here : i < a.length
  · refine ⟨[],a,tail,rfl,ok,atStart ok.size here _,by simpa using here,?_⟩
    rw [List.getElem?_append_left (by rw [emitLength];exact here)]
    simp
  · obtain ⟨pre,p,r,remainder,fragment,owns,inside,value⟩ :=
      describes op every false tail (i-a.length) (by omega)
    have start := owns.shift (markers a)
    rw [markerSize ok.size.1,Nat.add_sub_of_le (by omega)] at start
    refine ⟨a++pre,p,r,by rw [List.append_assoc,remainder],fragment,
      by rw [List.length_append];exact start,by rw [List.length_append];omega,?_⟩
    rw [List.getElem?_append_right (by rw [emitLength];omega),emitLength,value,
      List.length_append,decide_eq_false (by omega : ¬a.length+pre.length = 0),
      Bool.and_false,Bool.false_and,Nat.sub_sub]
termination_by xs.length

theorem span (op : Rewrite) (xs : Bytes) (i : Nat) (h : i < xs.length) :
    let j := owner (flags op 0 xs) i
    j ≤ i ∧ i-j < amount op (xs.drop j) ∧ amount op (xs.drop j) ≤ 4 := by
  obtain ⟨pre,p,r,eq,ok,own,le,_⟩ := describes op true true xs i h
  simp only [nearest own]
  rw [eq,List.drop_left]
  have val : (p++r).headD 0 = p.headD 0 := by
    cases p with
    | nil => exact (ok.size.1 rfl).elim
    | cons => rfl
  rw [amount,val]
  have bound := ok.size.2
  have before := own.before
  exact ⟨own.before,by omega,(op.unit_bounds _).2⟩

end Lane

end RCompress.Brotli.Segment
