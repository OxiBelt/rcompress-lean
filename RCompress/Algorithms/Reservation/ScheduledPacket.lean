import RCompress.Algorithms.Reservation.BatchCommit
import RCompress.Algorithms.Reservation.ReserveReplay

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

def decode (p : Limits) (a : History) (credit : Nat) (ts : List Token) :
    Except Fault (Bytes × History × Nat) :=
  match process p (stage a) credit ts with
  | .error e => .error e
  | .ok (out,left) => .ok (out.out.toList,release a.control out,left)

def result (a : History) : Except Fault (Bytes × LZ.State) → Except Fault (Bytes × History × Nat)
  | .error e => .error e
  | .ok (xs,t) => .ok (xs,push a xs.toArray,t.left)

variable {p : Limits} {a : History} {h : Bytes} {plan : List Nat}

theorem decodeEq (ok : Holds a p.window plan h) (credit : Nat) (ts : List Token) :
    decode p a credit ts = result a (feed p (LZ.start p h credit) ts) := by
  rw [decode,ok.stage.run]
  cases feed p (LZ.start p h credit) ts with
  | error => rfl
  | ok pair =>
    obtain ⟨xs,t⟩ := pair
    simp only [expected,result,Tape.out_append]
    simp [stage,Tape.append,push]

theorem failed {e : Fault} {credit : Nat} {ts : List Token}
    (ok : Holds a p.window plan h) :
    decode p a credit ts = .error e ↔ feed p (LZ.start p h credit) ts = .error e := by
  rw [decodeEq ok]
  cases feed p (LZ.start p h credit) ts with
  | error f => simp [result]
  | ok pair => obtain ⟨xs,t⟩ := pair;simp [result]

theorem succeeds {b : History} {credit left : Nat} {ts : List Token} {xs : Bytes}
    (ok : Holds a p.window plan h) :
    decode p a credit ts = .ok (xs,b,left) ↔
      Expands p h ts xs ∧ xs.length ≤ credit ∧
      b = push a xs.toArray ∧ left = credit-xs.length := by
  rw [decodeEq ok]
  constructor
  · intro hit
    cases run : feed p (LZ.start p h credit) ts with
    | error => rw [run,result] at hit;contradiction
    | ok pair =>
      obtain ⟨ys,t⟩ := pair
      obtain ⟨valid,budget,eq⟩ := feed_iff.mp run
      rw [run,result] at hit
      cases hit
      exact ⟨valid,budget,rfl,by rw [eq];rfl⟩
  · rintro ⟨valid,budget,rfl,rfl⟩
    rw [feed_iff.mpr ⟨valid,budget,rfl⟩,result]
    rfl

end Batch

end Buffer

end RCompress.LZ.Reservation
