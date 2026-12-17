import RCompress.Formats.Container.Rolling.OverflowCharge

import RCompress.Formats.Container.Connection

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

structure Session where
  reader : Reader
  repeated : Bool

abbrev Running := Option Session

def Related (k : Nat) : Running → Container.Live → Prop :=
  Option.Rel fun x y => Linked k x.reader y.stream ∧ x.repeated = y.previousRepeat

def stopped : Running → Bool
  | none => true
  | some a => a.reader.closed

theorem sameStop {k : Nat} {x : Running} {y : Container.Live}
    (ok : Related k x y) : Rolling.stopped x = Container.stopped y := by
  cases ok with
  | none => rfl
  | some link => exact link.1.closed

def setup (policy : Strategy) (k : Nat) (p : Policy) (s : Standard) (b : Container.Bank)
    (pos : Nat) (kind : Container.Kind) (x : Running) (codec : Codec) :
    Option (Reader × Nat) := do
  match codec with
  | .raw => none
  | .keep n =>
    let a ← x
    if kind.repeatOnly = true → a.repeated = true then some (a.reader,n) else none
  | .br n =>
    if Rolling.stopped x then some (start policy k s.context (ordinary s) false,n)
    else none
  | .shared n refs =>
    if Rolling.stopped x then
      let file ← Assembly.get p b kind pos refs
      some (start policy k s.context (file.compile s) true,n)
    else none

theorem setupEq {k : Nat} {x : Running} {y : Container.Live} (ok : Related k x y)
    (policy : Strategy) (p : Policy) (s : Standard) (b : Container.Bank) (pos : Nat)
    (kind : Container.Kind) (codec : Codec) :
    Option.Rel (fun a b => Linked k a.1 b.1 ∧ a.2 = b.2)
      (setup policy k p s b pos kind x codec) (connect p s b pos kind y codec) := by
  cases codec with
  | raw => exact .none
  | keep n =>
    cases ok with
    | none => exact .none
    | some rel =>
      simp only [setup,connect,Option.bind_eq_bind,Option.bind_some,canKeep,rel.2]
      split
      · exact .some ⟨rel.1,rfl⟩
      · exact .none
  | br n =>
    simp only [setup,connect,sameStop ok]
    split
    · exact .some ⟨begin ..,rfl⟩
    · exact .none
  | shared n refs =>
    simp only [setup,connect,sameStop ok]
    split
    · cases Assembly.get p b kind pos refs with
      | none => exact .none
      | some file => exact .some ⟨begin ..,rfl⟩
    · exact .none

end RCompress.Container.Rolling
