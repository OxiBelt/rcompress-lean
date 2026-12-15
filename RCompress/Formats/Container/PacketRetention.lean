import RCompress.Formats.Container.BacklogCredit
import RCompress.Formats.Container.DirectoryBuffers

namespace RCompress.Container.Stream

def LayoutState.pending : LayoutState → Debt
  | .compact _ => .prior []
  | .extended _ _ d => d

theorem LayoutState.pending_bound {f : Frame} {xs : Bytes} {cap : Nat}
    (wire : f.WireWord xs) (ok : Admitted cap f.chunks) (p : Profile) :
    let q := (LayoutState.result p f.flags f.entries).pending
    q.volume+5 ≤ xs.length ∧ 2*q.live.length+5 ≤ xs.length := by
  rw [result,start]
  split
  · rw [extended_fold,Debt.fold]
    exact Debt.resident wire ok
  · rw [compact_fold]
    have count := wire.count
    exact ⟨show 0+5 ≤ xs.length by omega,show 2*0+5 ≤ xs.length by omega⟩

namespace Extraction

structure Ledger where
  arrived : Nat
  delivered : Nat
  buffered : Nat
  headers : Nat
  rows : Nat
  bank : Nat
  collected : Nat
  remaining : Nat
  deriving Repr, BEq

def report (n buffered : Nat) (u : Cursor (LayoutState × State)) : Ledger :=
  let (pos,l,m,j) := u
  ⟨n,pos,buffered,l.pending.volume,l.pending.live.length,
    Collection.mass m.collected.bank.chunks,m.collected.volume,j⟩

def ledger {cap : Nat} (n : Nat) : Checkpoint cap → Option Ledger
  | .header _ => none
  | .words (.boundary u) => some (report n 0 u)
  | .words (.inside u s) => some (report n (retained s) u)

def Ledger.Fits (v : Ledger) (k cap : Nat) :=
  v.delivered ≤ v.arrived ∧ v.arrived-v.delivered < 9+min cap full ∧
  v.buffered ≤ v.arrived-v.delivered ∧ v.headers+5 ≤ v.delivered ∧
  2*v.rows+5 ≤ v.delivered ∧ v.bank+v.remaining = k ∧
  v.collected+v.remaining ≤ k

end Extraction
end RCompress.Container.Stream

namespace RCompress.Container.Stream.Extraction

variable {p : Policy} {s : Brotli.Standard} {k cap pos j n u : Nat}
  {layout : LayoutState} {m : Machine} {x : Bytes} {state : Checkpoint cap}
  {parts : List Bytes} {v : Ledger}

theorem Prefix.fits (ok : Prefix p s k cap x pos layout m j) (delivered : pos ≤ n)
    (waiting : n-pos < 9+min cap full) (small : u ≤ n-pos) :
    (report n u (pos,layout,m,j)).Fits k cap := by
  obtain ⟨rfl,_,paid,lower,f,wire,good,rfl,_⟩ := ok.invariant
  have h := LayoutState.pending_bound wire good p.profile
  exact ⟨delivered,waiting,small,h.1,h.2,paid,lower⟩

theorem header (hit : suspended p s k cap parts = some state)
    (h : ledger parts.flatten.length state = none) : parts.flatten.length ≤ 4 := by
  rcases state with rem|(_|_)
  · rw [suspended,Sink.paused_eq] at hit
    have eq := congrArg List.length (Sink.signature hit)
    rw [List.length_append,show Frame.signature.length = 4 from rfl] at eq
    omega
  · contradiction
  · contradiction

theorem retained_bound (hit : suspended p s k cap parts = some state)
    (bill : ledger parts.flatten.length state = some v) :
    v.arrived = parts.flatten.length ∧ v.Fits k cap := by
  rcases state with rem|phase
  · contradiction
  cases phase with
  | boundary c =>
    obtain ⟨i,q,t,left⟩ := c
    cases bill
    have deliveredPart := boundary.mp hit
    have same := deliveredPart.1
    exact ⟨rfl,deliveredPart.fits (by omega) (by omega) (Nat.zero_le _)⟩
  | inside c b =>
    obtain ⟨i,q,t,left⟩ := c
    cases bill
    obtain ⟨deliveredPart,_,pos,stored,age⟩ := inside hit
    exact ⟨rfl,deliveredPart.fits (by omega) age stored⟩

theorem Ledger.charged (ok : v.Fits k cap) :
    v.headers+v.buffered+5 ≤ v.arrived ∧
    2*v.rows+v.buffered+5 ≤ v.arrived ∧
    v.headers+v.buffered+v.bank+5+v.remaining ≤ v.arrived+k ∧
    v.collected ≤ v.bank := by
  unfold Fits at ok
  omega

end RCompress.Container.Stream.Extraction
