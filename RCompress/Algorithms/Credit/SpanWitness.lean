import RCompress.Algorithms.Credit.SpanTransfer

namespace RCompress.LZ.Credit

/-- A fixed output position reads the oldest required history byte.
    This position depends only on the parse. -/
theorem oldest (ts : List Token) (live : ∀ t ∈ ts, 0 < t.size) (pos : 0 < (bill ts).seed) :
    ∃ i < (bill ts).size, ∀ (p : Limits) (h x : Bytes), Expands p h ts x →
      x[i]? = h[h.length-(bill ts).seed]? := by
  induction ts with
  | nil => exact False.elim (Nat.lt_irrefl 0 pos)
  | cons t ts ih =>
    simp only [cons,thenDo,size] at pos ⊢
    obtain ⟨front,back⟩ := List.forall_mem_cons.mp live
    by_cases choose : (bill ts).seed-t.size ≤ (single t).seed
    · rw [Nat.max_eq_left choose]
      cases t with
      | lit => simp [single] at pos choose;omega
      | copy d n =>
        have positive : 0 < d := by simp only [single] at pos choose;omega
        refine ⟨0,by omega,?_⟩
        intro p h x e
        obtain ⟨a,b,ok,_,rfl⟩ := expands_cons.mp e
        have len : 0 < a.length := ok.positive
        have atZero := ok.2.2.2.2 0 len
        rw [List.getElem?_append_left len,atZero,Nat.add_zero,
          List.getElem?_append_left (by have := ok.2.2.2.1;omega)]
        rfl
    · obtain ⟨i,lt,first⟩ := ih back (by omega)
      refine ⟨t.size+i,by omega,?_⟩
      intro p h x e
      obtain ⟨a,b,ok,later,rfl⟩ := expands_cons.mp e
      have fit := (possible.mp ⟨_,later⟩).2.1
      rw [List.length_append,ok.size] at fit
      rw [List.getElem?_append_right (by rw [ok.size];omega),ok.size,Nat.add_sub_cancel_left,
        first _ _ _ later,List.length_append,ok.size,
        List.getElem?_append_left (by omega),Nat.max_eq_right (by omega)]
      congr 1;omega

end RCompress.LZ.Credit
