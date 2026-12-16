import RCompress.Formats.Brotli.Reference.WideChoice

import RCompress.Formats.Brotli.Header

namespace RCompress.Brotli.Singleton
open Wire Encode

structure Choice where
  window : Window
  config : ConfigId
  index : Index
  deriving Repr, DecidableEq, BEq

def Choice.Valid (c : Choice) (d : Nat) :=
  c.window.Valid true ∧ legal c.window.large c.config c.index d

def Choice.price (c : Choice) := c.window.wire.length + fee c.window.large c.config c.index

def normalWindow : Window := ⟨16,false⟩
def extendedWindow : Window := ⟨10,true⟩

def choose (d : Nat) : Choice :=
  if d ≤ ordinaryMax then ⟨normalWindow,(ordinary d).1,(ordinary d).2⟩
  else ⟨extendedWindow,wide,numeric (params true wide) d⟩

theorem windowCharge (w : Window) :
    (w.large = false → 1 ≤ w.wire.length) ∧ (w.large → w.wire.length = 14) := by
  constructor
  · intro small
    rw [Window.wire,ite_eq_right (by simp [small])]
    repeat' first | split | (simp [Wire.low_length];done)
  · intro big
    rw [Window.wire,ite_eq_left big,List.length_append,Wire.low_length]
    rfl

theorem selection {d : Nat} (lo : 0 < d) (hi : d ≤ wideMax) :
    (choose d).Valid d := by
  rw [choose]
  split
  next first => exact ⟨by simp [Window.Valid,normalWindow],(standard d lo first).1⟩
  next => exact ⟨by simp [Window.Valid,extendedWindow],(largeCode lo hi).1⟩

theorem charge (d : Nat) :
    (choose d).price = if d ≤ ordinaryMax then 1+ordinaryPrice d else 14+widePrice d := by
  rw [choose]
  split <;> rfl

end RCompress.Brotli.Singleton
