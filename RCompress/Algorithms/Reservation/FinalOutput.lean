import RCompress.Algorithms.Reservation.ReserveReplay

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

def bytesOf : Except Fault (Bytes × LZ.State) → Option Bytes
  | .error _ => none
  | .ok (out,_) => some out

/-- If this packet is final, release only the produced bytes. No
    consumer will read the updated history or remaining credit. -/
def finish (p : Limits) (a : History) (k : Nat) (ts : List Token) : Option Bytes :=
  match process p (Buffer.stage a) k ts with
  | .ok (t,_) => some t.out.toList
  | .error _ => none

variable {a : History} {p : Limits} {plan : List Nat} {h out : Bytes}

theorem finishEq (ok : Holds a p.window plan h) (k : Nat) (ts : List Token) :
    finish p a k ts = bytesOf (feed p (LZ.start p h k) ts) := by
  rw [finish,ok.stage.run]
  cases feed p (LZ.start p h k) ts with
  | error => rfl
  | ok pair =>
    obtain ⟨xs,s⟩ := pair
    simp [expected,Tape.out_append,Buffer.stage,bytesOf]

theorem bytesIff {k : Nat} {ts : List Token} :
    bytesOf (feed p (LZ.start p h k) ts) = some out ↔ Expands p h ts out ∧ out.length ≤ k := by
  constructor
  · intro yes
    cases run : feed p (LZ.start p h k) ts with
    | error => rw [run,bytesOf] at yes;contradiction
    | ok pair =>
      obtain ⟨xs,s⟩ := pair
      rw [run,bytesOf] at yes
      cases yes
      have fact := feed_iff.mp run
      exact ⟨fact.1,fact.2.1⟩
  · rintro ⟨valid,bound⟩
    rw [feed_iff.mpr ⟨valid,bound,rfl⟩,bytesOf]

end Scheduled
end RCompress.LZ.Reservation
