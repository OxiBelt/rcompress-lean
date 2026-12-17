import RCompress.Formats.Container.Rolling.ExactPortion

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

def advance (a : Reader) (input : Bytes) (n : Nat) : Option (Reader × Bytes) := do
  if a.flow.state.demand ≤ a.settings.limit ∧ a.claimed+n ≤ a.settings.limit then
    let next := Study.receive a.flow input
    let offered := prepare a next n
    let data ← preview next a.claimed n offered.1
    return (⟨a.settings,Trim.drain next,a.claimed+n,offered.2⟩,data)
  else none

def Paired (k n : Nat) (a : Reader × Bytes) (b : Channel × Bytes) :=
  a.2 = b.2 ∧ b.2.length = n ∧ Linked (k-n) a.1 b.1

variable {k : Nat} {a : Reader} {b : Channel}

theorem Linked.step (ok : Linked k a b) (input : Bytes) (n : Nat) :
    Option.Rel (Paired k n) (advance a input n) (Channel.advance (k+b.sent) b input n) := by
  have ⟨result,kept⟩ := ok.served input n
  rw [ok.count] at result
  simp only [advance,Channel.advance,ok.tracks.1.demand,ok.count,ok.cap,Resume.fastFeed_eq,
    result,Option.bind_eq_bind]
  split
  next allowed =>
    cases answer : (b.cursor.feed (k+b.sent) input).release b.sent n with
    | none => exact .none
    | some data =>
      have size := (Resume.Cursor.release_iff.mp answer).length
      refine .some ⟨rfl,size,?_,rfl,drainTracks (ok.receive input),?_,kept⟩
      · dsimp only
        have := ok.cap
        omega
      · simp only [Trim.drainEq,Flow.empty]
  next => exact .none

end RCompress.Container.Rolling
