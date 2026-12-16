import RCompress.Formats.Zstd.Reverse.ChoiceOffers

namespace RCompress.Zstd.Backward.Search
open LZ Wave Joint

def path (ts : List Token) (z : Ledger) : List Tagged := List.zip ts z.tags

variable {u : Bool} {n : Nat} {r : Repeats} {ts : List Token} {z : Ledger} {h v : Bytes}

theorem recover (enc : (tariff u n r).Encodes ts z) :
    tokens (path ts z) = ts ∧ Backward.tags (path ts z) = z.tags ∧
      z.state.need = compile (path ts z) := by
  induction enc with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | @cons ts e t o older hit ih =>
    have eq := (admitted.mp hit).2.1
    have tail : (Tariff.prepend e o).state.need = advance t o.tag e.state.need := by
      change o.prior.need = _
      exact congrArg (fun f : Offer State Nat => f.prior.need) eq
    rw [ih.2.2] at tail
    exact ⟨congrArg (t::·) ih.1,congrArg (o.tag::·) ih.2.1,tail⟩

theorem ledger (source : Expands Group.limits h ts v) (small : v.length ≤ n)
    (enc : (tariff u n r).Encodes ts z) :
    z.state = place u (n-v.length) (path ts z) ∧ z.bits + 16 = charged u (path ts z) := by
  induction source generalizing z with
  | nil =>
    obtain rfl := Tariff.nil.mp enc
    cases u <;> exact ⟨rfl,rfl⟩
  | @cons h t ts a b head tail ih =>
    obtain ⟨y,prev,o,hit,rfl⟩ := Tariff.cons.mp enc
    rw [List.length_append,head.size] at small
    obtain ⟨state,pay⟩ := ih (by omega) prev
    let i := n-(a++b).length
    have shift : n-b.length = i+t.size := by unfold i;rw [List.length_append,head.size];omega
    rw [shift] at state
    have eq := (admitted.mp hit).2.1
    generalize tag : o.tag = v at eq
    subst o
    change (applyTag u y.state (t,v)).1 = place u i ((t,v)::path ts y) ∧
      (applyTag u y.state (t,v)).2+y.bits+16 = charged u ((t,v)::path ts y)
    rw [state,Nat.add_assoc,pay]
    exact update u i (t,v) (path ts y) (Joined.Stored.Compact.safe head)

theorem correct (source : Expands Group.limits [] ts v)
    (enc : (tariff u v.length r).Encodes ts z) {b : Nat}
    (endPrice : (tariff u v.length r).close z = some b) :
    (∃ t, Runs r 0 (path ts z) t) ∧ price u (path ts z) = b := by
  have ⟨state,pay⟩ := ledger source (Nat.le_refl _) enc
  obtain ⟨ready,finalCost⟩ := closure.mp endPrice
  rw [Nat.sub_self] at state
  rw [(recover enc).2.2,exact_domain] at ready
  rw [finish,state,← Nat.add_assoc,pay,final] at finalCost
  exact ⟨ready,finalCost⟩

end RCompress.Zstd.Backward.Search
