import RCompress.Cost.SuffixStop
import RCompress.Cost.HeaderSpace

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

variable {k w q : Nat} {xs sent : Bytes} {c : Cursor k} {z : Delay k}
  {m : Mode k} {f : Bytes → Option Bytes} {prev : Option (Client k)}

/-- A completion after a pause leaves a strict suffix of the new input. -/
theorem resumes (ok : Delayed w sent f z) (hit : retry w z xs = .active c) :
    c.suffix.length < 8*xs.length := by
  obtain ⟨_,old,_,_,⟨⟨budget,safe⟩,_,eq⟩,no⟩ := ok
  have zero : Script.Counts w budget 0 {} := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have yes := (Script.correct (a := {}) (k := budget) safe zero (z.bits++unpack xs)).2.2
  rw [retry,route] at hit
  split at hit
  · contradiction
  next s b r status =>
    cases hit
    rw [Script.Trial.result,status,← eq] at yes
    obtain ⟨bits,read,form⟩ := (Grammar.run_iff ..).mp
      (show (coding z.start.env.large).run (old++unpack xs) = some ((s,b),r) from yes.symm)
    have short := Grammar.incomplete no read form
    have len := congrArg List.length form
    rw [List.length_append,unpack_length,List.length_append] at len
    change r.length < _;omega
  · contradiction

def ordinary : Mode k → Nat
  | .plain c => c.suffix.length
  | .staged _ => 0

def credit : Option (Client k) → Nat
  | some c => ordinary c.mode
  | none => 0

def offered : Route k → Nat
  | .active c => c.suffix.length
  | _ => 0

theorem supplied (ok : Resting w sent f m) (xs : Bytes) :
    offered (dispatch w m xs) ≤ ordinary m+8*xs.length := by
  cases m with
  | plain c => simp [dispatch,beginPacket,post,offered,ordinary]
  | staged d =>
    rw [dispatch]
    cases eq : retry w d xs with
    | active c =>
      rw [ordinary,Nat.zero_add];exact Nat.le_of_lt (resumes ok eq)
    | _ => exact Nat.zero_le _

/-- When the legacy pull fails, charge its entire input as an upper
    bound. A surviving coding pause incurs exactly the second scan size. -/
def paid (c : Cursor k) (out : LZ.Buffer) (q : Nat) :=
  match Capped.collect q c out with
  | none => c.suffix.length
  | some state =>
    match state.current.node with
    | .outer (.payload _ _ _ (.coded _)) => state.current.suffix.length
    | _ => 0

def charge (q : Nat) (out : LZ.Buffer) : Route k → Nat
  | .active c => paid c out q
  | _ => 0

theorem stagedCredit (w : Nat) (a : AtCode k) (bs : Bits) (out : LZ.Buffer) :
    credit ((lower w a bs).bind fun mode => pure ⟨out,mode⟩) = 0 := by rw [lower];split <;> rfl

theorem localPrice (w q : Nat) (out : LZ.Buffer) (r : Route k) :
    charge q out r + credit (respond w q out r) ≤ offered r := by
  cases r with
  | fail | wait => exact Nat.le_refl _
  | active c =>
    rw [charge,paid,respond,complete,offered]
    cases hit : Capped.collect q c out with
    | none => exact Nat.le_refl _
    | some s =>
      have le := (kept hit).length_le
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [convert];split
      next e b last n eq =>
        split
        · rw [stagedCredit,Nat.add_zero]
          exact le
        next no => exact (no _ _ _ _ eq).elim
      next no =>
        split
        next eq => exact (no _ _ _ _ eq).elim
        next => rw [Nat.zero_add];exact le

end RCompress.Brotli.Micro.Split
