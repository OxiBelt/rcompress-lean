import RCompress.Formats.Container.Rolling.ScheduledExtraction
import RCompress.Formats.Container.Rolling.OverflowCharge

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open Container.Stream

def Fits (k : Nat) (a : Reader) :=
  let debt := a.flow.state.stored.size-a.claimed
  a.flow.out = #[] ∧ a.settings.limit = k+a.claimed ∧ a.held ≤ k ∧
    a.held + a.used = max debt a.used ∧ a.resident ≤ 2*a.used ∧
    a.resident ≤ min a.flow.state.window a.settings.limit ∧
    a.resident + a.held ≤ max debt a.used + a.used ∧
    (a.closed = true → a.held = 0)

theorem Linked.fits {k : Nat} {a : Reader} {b : Channel} (ok : Linked k a b) :
    Fits k a := by
  have ⟨unionEq,queue,space,cap⟩ := ok.space
  have price : a.resident ≤ 2*a.used := ok.tracks.1.space.1.2.1
  dsimp only [Fits]
  rw [ok.tracks.1.size,ok.count,ok.cap]
  refine ⟨ok.clear,rfl,queue,unionEq,price,cap,space,?_⟩
  intro halt
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp halt).2
  rw [ok.count,ok.tracks.1.size] at same
  omega

theorem Matches.account {x : Status} {y : Extraction.State} (ok : Matches x y) :
    ∀ a, x.1.running = some a → Fits x.2 a.reader := by
  intro a live
  have pair := ok.2.2
  rw [live] at pair
  generalize y.1.live = active at pair
  cases pair with
  | some link => exact link.1.fits

/-- A prefix can be rejected later. No assumption of a legal ending
    or a successful export is needed for the committed channel bound. -/
theorem reachable {strategy : Strategy} {p : Policy} {s : Standard}
    {k : Nat} {cs : List Located} {a : Status}
    (hit : cs.foldlM (step strategy p s) ({},k) = some a) :
    a.2 ≤ k ∧ a.1.collected.volume+a.2 ≤ k ∧
      ∀ x, a.1.running = some x → Fits a.2 x.reader := by
  have init : Matches ({},k) ({},k) := ⟨rfl,rfl,.none⟩
  have eq := folded init strategy p s cs
  rw [hit,Extraction.execute_eq] at eq
  generalize out : execute p s {} k cs = result at eq
  cases eq with
  | @some _ state matchState =>
    obtain ⟨m,rem⟩ := state
    have bill := (execute_iff.mp out).cost
    refine ⟨?_,?_,matchState.account⟩
    · rw [matchState.1];exact bill.1
    · rw [matchState.2.1,matchState.1]
      exact Nat.le_trans bill.2.1 (by simp [Collection.volume])

end RCompress.Container.Rolling
