import RCompress.Spec.OpenExpense

namespace RCompress.Deflate.Allocate
open Collect Splice

variable {cap : Nat} {f : Entry} {pad : List Piece}

theorem bound (c : 0 < cap) (ok : Valid f)
    (legal : EditBudget.Legal f.segments cap pad) :
    ∃ b : Bool, (ticket cap f).debit + b.toNat ≤ EditBudget.actual f.raw f.segments pad ∧
      (ticket cap f).start ≤ EditBudget.amount f.segments pad +
        (if b then (ticket cap f).saved else 0) := by
  obtain ⟨take,ps,hit,len,cost⟩ := EditBudget.cover ok.located c legal
  have actual := EditBudget.bytes ok.located c hit
  obtain ⟨need,earn,paid⟩ := measured c ok
  rw [Ticket.start,need,paid,earn]
  refine ⟨EditBudget.useExtra _ take,len,?_⟩
  unfold EditBudget.amount at cost ⊢
  rw [← actual]
  cases take
  · simpa [EditBudget.useExtra]
  · unfold EditBudget.useExtra
    simp only [Bool.true_and,decide_eq_true_eq,↓reduceIte]
    split <;> omega

theorem takeOne (c : 0 < cap) (ok : Valid f) (take : Bool) :
    let t := ticket cap f
    ∃ e pad, t.write cap take = some e ∧ EditBudget.Legal f.segments cap pad ∧
      e.apply t.src.toList = Align.commit (f.segments++pad) ∧
      EditBudget.actual f.raw f.segments pad = t.debit + (EditBudget.useExtra t.saved take).toNat ∧
      e.touched t.src.size = EditBudget.actual f.raw f.segments pad ∧
      EditBudget.amount f.segments pad + (if take then t.saved else 0) = t.start := by
  obtain ⟨ps,hit⟩ := EditBudget.options c (Align.endAt 0 f.segments)
    (Pad.trailing f.raw f.segments) take
  have valid := EditBudget.accept ok.located hit
  have touched := Patch.edits ok.located valid.aligned
  have fee := EditBudget.bytes ok.located c hit
  have used := EditBudget.exact ok.located c hit
  obtain ⟨need,earn,paid⟩ := measured c ok
  refine ⟨Patch.render f.raw.toArray f.segments ps,ps,?_,valid,?_,?_,?_,?_⟩
  · rw [issue c ok,hit,Option.map_some]
  · change (Patch.render f.raw.toArray f.segments ps).apply f.raw.toArray.toList = _
    rw [List.toList_toArray,Patch.rewrite ok.located]
  · rw [need,earn];exact used
  · change (Patch.render f.raw.toArray f.segments ps).touched f.raw.toArray.size = _
    rw [List.size_toArray];exact touched
  · rw [Ticket.start,paid,earn];exact fee

end RCompress.Deflate.Allocate
