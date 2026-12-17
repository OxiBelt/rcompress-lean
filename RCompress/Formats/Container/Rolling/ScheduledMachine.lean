import RCompress.Formats.Container.Rolling.ScheduledContent

import RCompress.Formats.Container.Execute

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

structure Machine where
  collected : Collection := {}
  running : Running := none

def Machine.halt (m : Machine) := {m with running := none}

def advanceItem (strategy : Strategy) (p : Policy) (s : Standard) (a : Machine)
    (k pos : Nat) (v : Piece) : Option (Machine × Nat) := do
  match v with
  | .padding _ => return (a,k)
  | .directory _ | .footer _ =>
    if Rolling.stopped a.running then some (a.halt,k) else none
  | .content h _ input =>
    let (next,out) ← Rolling.decodeItem strategy p s a.collected.bank pos h.kind
      a.running k input h.codec
    let collected ← a.collected.add p.key ⟨pos,h,out⟩
    return (⟨collected,next⟩,k-out.length)

abbrev Status := Machine × Nat

def Matches (a : Status) (b : Container.Machine × Nat) :=
  a.2 = b.2 ∧ a.1.collected = b.1.collected ∧ Related a.2 a.1.running b.1.live

theorem transitionEq {x : Status} {y : Container.Machine × Nat} (ok : Matches x y)
    (strategy : Strategy) (p : Policy) (s : Standard) (pos : Nat) (v : Piece) :
    Option.Rel Matches (advanceItem strategy p s x.1 x.2 pos v)
      (transition p s y.1 y.2 pos v) := by
  rcases x with ⟨⟨collection,a⟩,k⟩
  rcases y with ⟨⟨other,b⟩,j⟩
  obtain ⟨budget,same,link⟩ := ok
  dsimp only at budget same link
  subst j
  subst other
  cases v with
  | padding => exact .some ⟨rfl,rfl,link⟩
  | directory | footer =>
    simp only [advanceItem,transition,sameStop link]
    split
    · exact .some ⟨rfl,rfl,.none⟩
    · exact .none
  | content h raw input =>
    simp only [advanceItem,transition,Option.bind_eq_bind]
    apply both (decodeEq link strategy p s collection.bank pos h.kind input h.codec)
    rintro ⟨new,bytes⟩ ⟨old,xs⟩ ⟨eq,_,next⟩ _
    change bytes = xs at eq
    subst xs
    cases collection.add p.key ⟨pos,h,bytes⟩ with
    | none => exact .none
    | some z => exact .some ⟨rfl,rfl,next⟩

end RCompress.Container.Rolling
