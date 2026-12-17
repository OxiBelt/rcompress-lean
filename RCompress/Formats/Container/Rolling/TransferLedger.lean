import RCompress.Formats.Container.Rolling.RetiredDebt

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- This observer replays the charged operation. The decoder does
    not call it. A port can count the sizes during the existing step. -/
def measure (strategy : Strategy) (p : Policy) (s : Standard) (b : Container.Bank)
    (pos : Nat) (kind : Container.Kind) (x : Running) (k : Nat) (input : Bytes)
    (codec : Codec) : Nat × Nat :=
  match setup strategy k p s b pos kind x codec with
  | none => (0,0)
  | some (q,n) => ((additions q input n).length,rotations q input n)

def Pays (old new : Running) (n : Nat) (fee : Nat × Nat) :=
  fee.1 + debt old ≤ n + debt new ∧ fee.2 + rear new ≤ fee.1 + rear old

variable {k pos : Nat} {x y : Running} {p : Policy} {s : Standard}
    {bank : Container.Bank} {strategy : Strategy} {kind : Container.Kind}
    {input out : Bytes} {codec : Codec}

theorem itemFee (ok : Valid k x)
    (hit : Rolling.decodeItem strategy p s bank pos kind x k input codec = some (y,out)) :
    Pays x y (codec.count.getD input.length) (measure strategy p s bank pos kind x k input codec) := by
  rw [Rolling.decodeItem] at hit
  split at hit
  next raw =>
    subst codec
    split at hit
    next allowed =>
      cases hit
      obtain ⟨d,r⟩ := ok.empty allowed.1
      rw [Pays,d,r]
      simp [measure,setup,debt,rear]
    next => contradiction
  next =>
    obtain ⟨⟨a,n⟩,link,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨z,bytes⟩,step,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have ⟨prior,staged,declared⟩ := setupDebt ok link
    rw [measure,link,declared]
    rw [Pays,← prior,← staged]
    exact ⟨(stepBound step).1,(stepBound step).2.1⟩

def fee (strategy : Strategy) (p : Policy) (s : Standard) (u : Status)
    (pos : Nat) : Piece → Nat × Nat
  | .content h _ xs =>
    measure strategy p s u.1.collected.bank pos h.kind u.1.running u.2 xs h.codec
  | _ => (0,0)

theorem due {a b : Status} {v : Piece} (ok : Valid a.2 a.1.running)
    (hit : advanceItem strategy p s a.1 a.2 pos v = some b) :
    Pays a.1.running b.1.running v.declared (fee strategy p s a pos v) := by
  cases v with
  | padding =>
    cases hit
    simp [Pays,fee,Piece.declared]
  | directory | footer =>
    simp only [advanceItem] at hit
    split at hit
    next stopped =>
      cases hit
      have paid := ok.empty stopped
      rw [Pays,paid.1,paid.2]
      simp [fee,Piece.declared,Machine.halt,debt,rear]
    next => contradiction
  | content h raw input =>
    obtain ⟨⟨u,bytes⟩,step,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    exact itemFee ok step

end RCompress.Container.Rolling
