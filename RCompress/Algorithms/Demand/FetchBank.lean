import RCompress.Algorithms.Demand.DemandPrepare

namespace RCompress.LZ.Demand

/-- An update can reuse locations outside a promised interval. -/
structure Bank (α σ : Type) where
  read : σ → Nat → α
  save : σ → Nat → α → σ
  retain : Nat
  writes : ∀ c i a, read (save c i a) i = a
  keeps : ∀ c i a j, j ≠ i → i ≤ j+retain → j ≤ i+retain → read (save c i a) j = read c j

variable {α σ : Type}

def Bank.store (bank : Bank α σ) (mode : Restore α) (op : Updates α) (c : σ) (q : Query) :=
  bank.save c (finish q) (q.evaluate op mode (bank.read c))

def Bank.exec (bank : Bank α σ) (mode : Restore α) (op : Updates α) (qs : List Query) (c : σ) :=
  qs.foldl (bank.store mode op) c

def Bank.Agrees (bank : Bank α σ) (f : Bytes → α) (h : Bytes) (want : Set) (c : σ) :=
  ∀ i ∈ want, bank.read c i = f (h.take i)

theorem Bank.split (bank : Bank α σ) (mode : Restore α) (op : Updates α)
    (qs tail : List Query) (c : σ) :
    bank.exec mode op (qs++tail) c = bank.exec mode op tail (bank.exec mode op qs c) :=
  List.foldl_append

end RCompress.LZ.Demand
