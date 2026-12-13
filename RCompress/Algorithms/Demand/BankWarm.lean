import RCompress.Algorithms.Demand.BankPlan

namespace RCompress.LZ.Demand.Bank

variable {α σ : Type} {f : Bytes → α} {op : Updates α} {mode : Restore α}
  {bank : Bank α σ} {h x : Bytes} {p : Limits} {ts : List Token}

def feed (bank : Bank α σ) (op : Updates α) (z : Nat × σ) (b : UInt8) : Nat × σ :=
  (z.1+1,bank.save z.2 (z.1+1) (op.literal (bank.read z.2 z.1) b))

def warm (bank : Bank α σ) (op : Updates α) (seed : α) (empty : σ) (xs : Bytes) :=
  xs.foldl (bank.feed op) (0,bank.save empty 0 seed)

def Warm (bank : Bank α σ) (f : Bytes → α) (h : Bytes) (c : Nat × σ) :=
  c.1 = h.length ∧ ∀ j, h.length-bank.retain ≤ j → j ≤ h.length →
    bank.read c.2 j = f (h.take j)

theorem add (rule : Preserves op f) {z : Nat × σ} (ok : bank.Warm f h z) (b : UInt8) :
    bank.Warm f (h++[b]) (bank.feed op z b) := by
  have now := ok.2 h.length (Nat.sub_le ..) (Nat.le_refl _)
  rw [List.take_length] at now
  simp only [Warm,feed,ok.1,now,rule.literal,List.length_append,List.length_singleton]
  refine ⟨trivial,fun j lo hi => ?_⟩
  by_cases eq : j = h.length+1
  · subst j
    rw [bank.writes,List.take_of_length_le (by simp)]
  · rw [bank.keeps _ _ _ _ eq (by omega) (by omega),List.take_append_of_le_length (by omega)]
    exact ok.2 j (by omega) (by omega)

theorem warmed (rule : Preserves op f) (h : Bytes) (empty : σ) :
    bank.Warm f h (bank.warm op (f []) empty h) := by
  suffices ∀ ys : Bytes, bank.Warm f ys.reverse (bank.warm op (f []) empty ys.reverse) by
    simpa using this h.reverse
  intro ys
  induction ys with
  | nil =>
    refine ⟨rfl,fun j _ hi => ?_⟩
    have eq : j = 0 := by simpa using hi
    subst j;exact bank.writes ..
  | cons b ys ih =>
    rw [List.reverse_cons,warm,List.foldl_append]
    exact add rule ih b

theorem ready (rule : Preserves op f) (valid : Expands p h ts x)
    (space : p.window ≤ bank.retain) (cap : Nat) (empty : σ) :
    bank.Agrees f h (solve cap h.length ts (last (h.length+x.length))).need
      (bank.warm op (f []) empty h).2 := by
  intro j mem
  have need := required valid (roots := last (h.length+x.length))
    (fun i hit => by rw [last_iff.mp hit];omega) cap j mem
  exact (warmed rule h empty).2 j (by omega) need.2

end RCompress.LZ.Demand.Bank
