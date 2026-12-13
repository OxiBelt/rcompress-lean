import RCompress.Algorithms.Demand.BankWarm
import RCompress.Algorithms.Demand.Wheel

namespace RCompress.LZ.Demand

variable {α σ : Type} {f : Bytes → α} {op : Updates α} {mode : Restore α}
    {bank : Bank α σ} {h x : Bytes} {p : Limits} {ts : List Token} {k : Nat}

structure Summary (α : Type) where
  length : Nat
  before : α
  after : α
  deriving Repr, BEq

def meaning (f : Bytes → α) (h x : Bytes) : Summary α :=
  ⟨x.length,f h,f (h++x)⟩

def Bank.summarize (bank : Bank α σ) (op : Updates α) (mode : Restore α)
    (seed : α) (init : σ) (h : Bytes) (n : Nat) (s : Script) : Summary α :=
  let (base,c) := bank.warm op seed init h
  let before := bank.read c base
  let finish := bank.exec mode op s.plan c
  ⟨n-base,before,bank.read finish n⟩

theorem Bank.correct (rule : Preserves op f) (ok : mode.Valid f) (valid : Expands p h ts x)
    (space : p.window+max 1 p.maxLength ≤ bank.retain) (empty : σ) :
    bank.summarize op mode (f []) empty h (h.length+x.length)
      (solve mode.width h.length ts (last (h.length+x.length))) = meaning f h x := by
  have init := bank.ready rule valid (by omega) mode.width empty
  have goal := bank.verifies rule ok valid space
    (roots := last (h.length+x.length)) (fun i mem => by rw [last_iff.mp mem];omega)
    init (h.length+x.length) (last_iff.mpr rfl)
  have setup := bank.warmed rule h empty
  have before := setup.2 h.length (Nat.sub_le ..) (Nat.le_refl _)
  rw [List.take_length] at before
  rw [List.take_of_length_le (by simp)] at goal
  simp only [Bank.summarize,setup.1,before,goal,Nat.add_sub_cancel_left,meaning]

def span (p : Limits) := p.window+max 1 p.maxLength

def run (p : Limits) (op : Updates α) (mode : Restore α) (seed : α)
    (h : Bytes) (k : Nat) (ts : List Token) : Option (Summary α) :=
  (prepare p mode.width h.length k ts).map fun (n,s) =>
    (Wheel.bank α (span p)).summarize op mode seed (Wheel.new _ seed) h n s

theorem run_iff (rule : Preserves op f) (ok : mode.Valid f) {answer : Summary α} :
    run p op mode (f []) h k ts = some answer ↔
      ∃ x, Expands p h ts x ∧ x.length ≤ k ∧ answer = meaning f h x := by
  rw [run,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨i,s⟩,hit,rfl⟩
    obtain ⟨out,valid,bound,rfl,rfl⟩ := prepare_iff.mp hit
    exact ⟨out,valid,bound,Bank.correct rule ok valid (Nat.le_refl _) _⟩
  · rintro ⟨out,valid,bound,rfl⟩
    exact ⟨_,finishes valid bound _,Bank.correct rule ok valid (Nat.le_refl _) _⟩

end RCompress.LZ.Demand
