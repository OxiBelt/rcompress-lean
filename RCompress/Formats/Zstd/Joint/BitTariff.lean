import RCompress.Formats.Zstd.Joint.DeferredLiterals
import RCompress.Algorithms.Waves.ParserReplay
import RCompress.Algorithms.Waves.DirectOracle

namespace RCompress.LZ.Wave.Joint

/-- Deterministic specialization with a state-dependent terminal
    charge. The work ledger is outside the continuation key. -/
structure Machine (σ : Type) where
  empty : σ
  next : Token → σ → σ × Nat
  close : σ → Nat

namespace Machine

variable {σ : Type} (m : Machine σ)

def tariff : Tariff σ Unit where
  initial := m.empty
  offers t s := [⟨(m.next t s).1,(),(m.next t s).2⟩]
  finish s := some (m.close s)

def record : List Token → Encoding σ Unit
  | [] => ⟨m.empty,[],0⟩
  | t::ts =>
    let old := record ts
    let step := m.next t old.state
    ⟨step.1,()::old.tags,step.2+old.bits⟩

def cost (ts : List Token) := (m.record ts).bits + m.close (m.record ts).state

theorem single (ts : List Token) : m.tariff.all ts = [m.record ts] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [Tariff.all,ih];rfl

theorem unique {ts : List Token} {e : Encoding σ Unit} :
    m.tariff.Encodes ts e ↔ e = m.record ts := by
  rw [← Tariff.exact,single,List.mem_singleton]

theorem charges {ts : List Token} {b : Nat} :
    m.tariff.Prices ts b ↔ m.cost ts = b := by
  simp only [Tariff.Prices,unique,exists_eq_left]
  simp [Tariff.close,tariff,cost]

theorem projection {h v : Bytes} {p : Limits} {domain : Domain} {w cap : Nat}
    {x : Solution σ Unit} (legal : Sound domain p h v) (wide : 0 < w)
    (ok : Real m.tariff domain w cap x) :
    x.price = (m.cost x.tokens,Direct.Period.cost w cap x.tokens) := by
  have src := legal _ ok.1
  have price := m.charges.mp (show m.tariff.Prices x.tokens x.price.1 from
    ⟨_,ok.2.1,ok.2.2.1⟩)
  have len := (Direct.optimal (Direct.live (Shortcut.accurate cap src) wide)).2.1
  rw [← Direct.Period.witness_eq,← Direct.Period.result src wide] at len
  exact Prod.ext price.symm (ok.2.2.2.2.2.symm.trans len)

end Machine
end RCompress.LZ.Wave.Joint

namespace RCompress.Zstd.Joined
open LZ LZ.Wave.Joint

def literal : Token → Nat
  | .lit _ => 8
  | .copy .. => 0

def machine : Machine Late where
  empty := .raw
  next t s :=
    let p := move s t
    (p.1,p.2 + literal t)
  close := endCharge

theorem representation (ts : List Token) :
    (machine.record ts).state = (account ts).1 ∧
      (machine.record ts).bits = (account ts).2 + 8*(Group.pool ts).length := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    have len : 8*(Group.pool (t::ts)).length = literal t+8*(Group.pool ts).length := by
      cases t <;> simp [Group.pool,literal] <;> omega
    rw [account,Machine.record,len]
    dsimp only
    rw [ih.1,ih.2]
    simp only [machine];exact ⟨True.intro,by omega⟩

theorem priced (ts : List Token) : machine.cost ts = BitPath.score ts := by
  rw [Machine.cost,(representation ts).1,(representation ts).2,score];rfl

theorem exact_price {ts : List Token} {b : Nat} :
    machine.tariff.Prices ts b ↔ BitPath.score ts = b := by
  rw [Machine.charges,priced]

end RCompress.Zstd.Joined
