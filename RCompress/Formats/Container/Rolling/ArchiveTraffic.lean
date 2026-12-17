import RCompress.Formats.Container.Rolling.TransferLedger

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- A reference observer for the step charges. It is intentionally
    separate from the decoder and may repeat parsing for measurement. -/
def audit (strategy : Strategy) (p : Policy) (s : Standard) (u : Status) :
    List Located → Option (Status × Nat × Nat)
  | [] => some (u,0,0)
  | x::xs => do
    let next ← step strategy p s u x
    let (last,r,t) ← audit strategy p s next xs
    let bill := fee strategy p s u x.offset x.chunk.value
    return (last,bill.1+r,bill.2+t)

variable {strategy : Strategy} {p : Policy} {s : Standard}
    {u v : Status} {y : Stream.Extraction.State} {cs : List Located} {r t : Nat}

theorem erases (strategy : Strategy) (p : Policy) (s : Standard) (u : Status) (cs : List Located) :
    (audit strategy p s u cs).map Prod.fst = cs.foldlM (step strategy p s) u := by
  induction cs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rw [audit,List.foldlM_cons]
    cases step strategy p s u x with
    | none => rfl
    | some z =>
      simp only [Option.bind_eq_bind,Option.bind_some,← ih z]
      cases audit strategy p s z xs with
      | none => rfl
      | some payload => obtain ⟨_,_,_⟩ := payload;rfl

theorem account (ok : Matches u y) (hit : audit strategy p s u cs = some (v,r,t)) :
    Pays u.1.running v.1.running (declared cs) (r,t) ∧ (∃ z, Matches v z) := by
  induction cs generalizing u y r t with
  | nil =>
    cases hit
    exact ⟨by simp [Pays,declared],_,ok⟩
  | cons x xs ih =>
    rw [audit] at hit
    obtain ⟨next,head,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨last,a,b⟩,rest,final⟩ := Option.bind_eq_some_iff.mp more
    cases final
    have one := due (p := p) (s := s) (strategy := strategy)
      (pos := x.offset) (v := x.chunk.value) ok.account head
    have link := transitionEq ok strategy p s x.offset x.chunk.value
    change Option.Rel Matches (step strategy p s u x) _ at link
    rw [head] at link
    generalize transition p s y.1 y.2 x.offset x.chunk.value = answer at link
    cases link with
    | some pair =>
      obtain ⟨two,done⟩ := ih pair rest
      refine ⟨?_,done⟩
      simp only [declared,Pays,List.map_cons,List.sum_cons] at one two ⊢
      constructor <;> omega

end RCompress.Container.Rolling
