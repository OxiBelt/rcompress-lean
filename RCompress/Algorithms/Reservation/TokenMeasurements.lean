import RCompress.Algorithms.Reservation.TokenInvoice
import RCompress.Algorithms.Reservation.CompactInflate

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

namespace Survey

def forecast (w : Nat) (plan : List Nat) (pos : Nat) : List (List Token) → List Row
  | [] => []
  | ts::rest =>
    if rest.isEmpty then [] else
      project w plan pos ts :: forecast w plan (pos + Tape.output ts) rest

def observed (p : Limits) (a : Buffer.History) (left : Nat) :
    List (List Token) → Option (Bytes × List Row)
  | [] => some ([],[])
  | ts::rest =>
    if rest.isEmpty then (Scheduled.finish p a left ts).map (·,[])
    else
      match packet p a left ts with
      | .error _ => none
      | .ok (out,b,k) =>
        (observed p b k rest).map fun answer => (out++answer.1,witness a b out::answer.2)

variable {p : Limits} {a : Buffer.History} {plan : List Nat} {prior : Bytes}

theorem exact (ok : Buffer.Holds a p.window plan prior) (left : Nat)
    (parts : List (List Token)) :
    observed p a left parts =
      (batches p a left parts).map (·,forecast p.window plan prior.length parts) := by
  induction parts generalizing a left prior with
  | nil => rfl
  | cons ts rest ih =>
    rw [observed,batches,forecast]
    split
    · rfl
    · cases result : packet p a left ts with
      | error => rfl
      | ok pair =>
        obtain ⟨out,b,k⟩ := pair
        obtain ⟨live,len,eq,_⟩ := entry ok result
        simp only [ih live,eq,List.length_append,len]
        cases batches p b k rest <;> rfl

theorem count (w : Nat) (plan : List Nat) (pos : Nat) (parts : List (List Token)) :
    (forecast w plan pos parts).length = parts.length-1 := by
  induction parts generalizing pos with
  | nil => rfl
  | cons ts rest ih =>
    rw [forecast]
    cases rest with
    | nil => rfl
    | cons _ _ => simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
        List.length_cons,ih];simp

end Survey

end Deflate

end RCompress.LZ.Reservation.Compact
