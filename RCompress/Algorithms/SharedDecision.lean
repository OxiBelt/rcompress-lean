import RCompress.Algorithms.SharedWriter
import RCompress.Algorithms.SharedTail
import RCompress.Formats.Deflate.PrefixMenu

namespace RCompress.Deflate.Cache
open LZ

inductive Choice where
  | old (raw : Bytes)
  | new (p : Pick)

def price : Choice → Nat
  | .old xs => xs.length
  | .new p => p.bytes

def write (tail : List Token) : Choice → Bytes
  | .old xs => xs
  | .new p => Pick.write tail p

def initial (s : Tail) (v : Bind.View) : Choice :=
  if (Credit.bill v.tokens).seed = 0 then .old v.raw
  else .new (offer s (opened v.history.toArray v.tokens (Credit.stop limits v.tokens)))

def build (s : Tail) (x : Bytes) (parser : Training.Source) : Choice :=
  .new (offer s (parser.tokens [] x))

variable {pre tail : List Token} {x y : Bytes} {dict : Option Bytes} {k : Nat} {bs : Bytes}
    {v : Bind.View}

theorem emitted (ok : Expands limits [] (pre++tail) x) :
    write tail (.new (offer (capture tail) pre)) = Detach.emit (pre++tail) := by
  rw [write,quote ok,Detach.emit]
  split
  · rfl
  · rfl

def Paid (tail : List Token) (ch : Choice) := price ch = (write tail ch).length

theorem existing (ok : Bind.Source dict k bs v x) :
    let ts := v.tokens.drop (Credit.stop limits v.tokens)
    Paid ts (initial (capture ts) v) ∧ write ts (initial (capture ts) v) = Detach.chooseRaw v := by
  intro tail
  rw [initial,Detach.chooseRaw];split
  next => exact ⟨rfl,rfl⟩
  next =>
    have bound := (Credit.through 0 (Credit.stop limits v.tokens) v.tokens).mpr
      (by rw [Credit.stop_eq ok.widen];exact Nat.le_refl _)
    rw [Nat.zero_add] at bound
    have eq := pieces v.history.toArray v.tokens bound
    have valid := Detach.noHistory ok
    rw [Detach.fresh,eq] at valid
    refine ⟨charge valid,?_⟩
    rw [Detach.fresh,eq]
    exact emitted valid

theorem alternate (ok : Bind.Source dict k bs v x)
    (stage : Refresh.stage v.history v.tokens = some (y,tail)) (parser : Training.Source) :
    Paid tail (build (capture tail) y parser) ∧
      write tail (build (capture tail) y parser) = Detach.emit (Refresh.replace parser (y,tail)) := by
  rw [Refresh.portion ok.widen] at stage
  cases stage
  have valid := Credit.splice ok.widen (Nat.le_refl _) (parser.valid ..)
  exact ⟨charge valid,emitted valid⟩

end RCompress.Deflate.Cache
