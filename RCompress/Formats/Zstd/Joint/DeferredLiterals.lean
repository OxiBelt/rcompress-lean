import RCompress.Formats.Zstd.Joint.FusedParseZstd

namespace RCompress.Zstd.Joined
open LZ RCompress.Zstd.Quotient

/-- The second component counts only committed sequence bits.
    Source literal bytes and the 17 initial bits are separate. -/
def move (s : Late) : Token → Late × Nat
  | .lit _ => (s.more,0)
  | .copy d n =>
    let close := s.resolve 0
    let next := takeMatch close.1 s.done (d+3) n
    (next.1,close.2+next.2)

def account : List Token → Late × Nat
  | [] => (.raw,0)
  | t::ts =>
    let later := account ts
    let head := move later.1 t
    (head.1,head.2+later.2)

def count : List Token → Nat
  | [] => 0
  | .lit _::ts => count ts
  | .copy ..::ts => count ts + 1

def finish (p : Nat) (ts : List Token) : Summary :=
  let result := account ts
  let final := result.1.resolve p
  ⟨final.1,result.2+final.2,count ts⟩

theorem tag (ts : List Token) : (account ts).1.done = (count ts == 0) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit b => exact (stays (account ts).1).trans ih
    | copy d n =>
      simp only [account,move,takeMatch,Late.done,count]
      simp

theorem last (q : Sequence) (qs : List Sequence) : tally (q::qs) = prepend q (tally qs) := rfl

theorem exact (ts : List Token) (p : Nat) : tally (Group.groups p ts) = finish p ts := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit b =>
      rw [Group.groups,ih]
      simp only [finish,account,move,count,more,Nat.zero_add]
    | copy d n =>
      rw [Group.groups,last,ih,delayed]
      simp only [finish,account,move,count,tag,Summary.mk.injEq,true_and,and_true]
      omega

theorem count_eq (ts : List Token) (p : Nat) : (Group.groups p ts).length = count ts := by
  rw [← RCompress.Zstd.Quotient.count_eq,exact];rfl

def endCharge (s : Late) := (if s.done then 0 else 17) + (s.resolve 0).2

theorem score (ts : List Token) :
    BitPath.score ts = (account ts).2 + 8*(Group.pool ts).length + endCharge (account ts).1 := by
  simp only [BitPath.score,BitPath.key,exact,finish,endCharge,tag,beq_iff_eq,Nat.zero_add]
  split <;> omega

end RCompress.Zstd.Joined
