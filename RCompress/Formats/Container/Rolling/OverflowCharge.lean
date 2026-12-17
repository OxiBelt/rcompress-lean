import RCompress.Formats.Container.Rolling.LiveUnion

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- Counts for the transfer path alone. Preview parsing and original
    entropy decoding are separate from these output reads. -/
def additions (a : Reader) (input : Bytes) (n : Nat) :=
  gather (Study.receive a.flow input) a.claimed n

def rotations (a : Reader) (input : Bytes) (n : Nat) :=
  (a.pending.put (additions a input n)).turns n

theorem stepBound {a b : Reader} {input out : Bytes} {n : Nat}
    (hit : advance a input n = some (b,out)) :
    (additions a input n).length+a.held ≤ n+b.held ∧
      rotations a input n+b.pending.rear.length ≤ (additions a input n).length+a.pending.rear.length ∧
      b.claimed = a.claimed+n := by
  rw [advance] at hit
  split at hit
  next =>
    obtain ⟨data,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    have cost := conserve a.pending (additions a input n) n
    have turns := Pending.balance a.pending (additions a input n) n
    simp only [Reader.held,rotations,additions,prepare,Pending.issue,Pending.view,
      List.length_append,List.length_reverse] at cost turns ⊢
    exact ⟨by omega,by omega,trivial⟩
  next => contradiction

inductive Charge : Reader → Reader → Nat → Nat → Nat → Prop where
  | idle {a} : Charge a a 0 0 0
  | next {a b c input out n reads moves asks} :
    advance a input n = some (b,out) → Charge b c reads moves asks →
    Charge a c ((additions a input n).length+reads) (rotations a input n+moves) (n+asks)

theorem Charge.bound {a b : Reader} {reads moves asks : Nat}
    (trace : Charge a b reads moves asks) :
    reads+a.held ≤ asks+b.held ∧ moves+b.pending.rear.length ≤ reads+a.pending.rear.length ∧
      b.claimed = a.claimed+asks := by
  induction trace with
  | idle => simp
  | next hit _ ih =>
    obtain ⟨one,two,three⟩ := stepBound hit
    omega

theorem total {p : Strategy} {k j reads moves asks : Nat} {ctx : ContextTables}
    {src : Sources} {ext : Bool} {a : Reader} {b : Channel}
    (trace : Charge (start p k ctx src ext) a reads moves asks)
    (ok : Linked j a b) :
    moves ≤ reads ∧ reads ≤ max b.sent b.cursor.stage.produced ∧ a.claimed = asks := by
  have bounds := trace.bound
  simp only [Reader.held,start,List.length_nil,Nat.zero_add,Nat.add_zero] at bounds
  have amount := ok.held
  unfold Reader.held at amount
  have eq := ok.count
  omega

end RCompress.Container.Rolling
