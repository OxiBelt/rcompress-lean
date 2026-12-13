import RCompress.Formats.Brotli.Resume.Prefix
import RCompress.Formats.Brotli.Store

namespace RCompress.Brotli.Micro
open Wire

def next (t : ContextTables) (c : Coding) (s : Category) (x y : UInt8) :
    Grammar (UInt8 × Category) := do
  let kind ← s.request
  let mode ← Grammar.requireSome (c.modes[kind.current]?)
  let book ← Grammar.requireSome (c.literal kind.current (contextID t mode x y))
  let b ← book.symbol
  if b < 256 then return (UInt8.ofNat b,kind)
  else Grammar.reject

variable {t : ContextTables} {c : Coding} {s : Category} {x y z : UInt8}
  {a : Category} {bs r : Bits}

theorem readNext (t : ContextTables) (c : Coding) (s : Category) (x y : UInt8)
    (rev : Bytes) (n : Nat) (bs : Bits) :
    (literals t c s x y rev (n+1)).run bs =
      ((next t c s x y).run bs).bind (fun ((b,k),tail) =>
        (literals t c k b x (b::rev) n).run tail) := by
  simp only [next,literals,Grammar.run_bind,Option.bind_assoc]
  repeat' (first | rfl | apply congrArg;funext p;rcases p with ⟨a,r⟩)
  split
  · rfl
  · rfl

def prepend (rev : Bytes) (u : Inserted) : Inserted :=
  {u with bytes := rev.reverse ++ u.bytes}

theorem accumulated (t : ContextTables) (c : Coding) (s : Category) (x y : UInt8)
    (rev more : Bytes) (n : Nat) (bs : Bits) :
    (literals t c s x y (rev++more) n).run bs =
      ((literals t c s x y rev n).run bs).map fun (out,tail) => (prepend more out,tail) := by
  induction n generalizing s x y rev bs with
  | zero =>
    simp [literals,prepend,Grammar.run_pure]
  | succ n ih =>
    rw [readNext,readNext]
    cases (next t c s x y).run bs
    · rfl
    next val =>
      simp only [Option.bind_some]
      exact ih _ _ _ (val.1.1::rev) _

theorem carry (h : History) (b : UInt8) :
    (h.put [b]).prior 1 = b ∧ (h.put [b]).prior 2 = h.prior 1 := by
  simp [History.prior,History.put]
  by_cases nonempty : 1 ≤ h.bytes.size
  · simp [nonempty,Array.getElem?_push,show h.bytes.size-1 < h.bytes.size by omega,
      show h.bytes.size-1 ≠ h.bytes.size by omega]
  · simp [nonempty]

end RCompress.Brotli.Micro
