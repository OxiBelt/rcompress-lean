import RCompress.Algorithms.Checkpoint.FaultSurvey

namespace RCompress.LZ.Checkpoint
open Credit

def part (p : Limits) (n k : Nat) (s : Credit.Span) (ts : List Token) :=
  scan p (n+s.size) (k-s.size) s ts

def inspect (p : Limits) (n k : Nat) (s : Credit.Span) :
    List (List Token) → Except Fault Credit.Span
  | [] => .ok s
  | ts :: rest =>
    match part p n k s ts with
    | .error f => .error f
    | .ok u => inspect p n k u rest

theorem partAppend (p : Limits) (n k : Nat) (s : Credit.Span) (ts us : List Token) :
    part p n k s (ts++us) = match part p n k s ts with
      | .error f => .error f
      | .ok u => part p n k u us := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    have step (xs : List Token) : part p n k s (t::xs) =
        if t.size ≤ k-s.size then
          if accepts p (n+s.size) t then part p n k (thenDo s (single t)) xs
          else .error .invalid
        else .error .outputLimit := by
      simp only [part,scan,thenDo,Credit.size,Nat.sub_sub,Nat.add_assoc]
    rw [List.cons_append,step,step]
    split
    · split
      · exact ih _
      · rfl
    · rfl

theorem inspectEq (p : Limits) (n k : Nat) (s : Credit.Span) (groups : List (List Token)) :
    inspect p n k s groups = part p n k s groups.flatten := by
  induction groups generalizing s with
  | nil => rfl
  | cons ts groups ih =>
    rw [inspect,List.flatten_cons,partAppend]
    cases part p n k s ts with
    | ok u => exact ih _
    | error => rfl

theorem grouped (p : Limits) (n k : Nat) (chunks : List (List Token)) :
    inspect p n k Credit.empty chunks = survey p n k chunks.flatten := by
  rw [inspectEq];rfl

end RCompress.LZ.Checkpoint
