import RCompress.Algorithms.Credit.SpanTransfer
import RCompress.Algorithms.Credit.SpanAgree

namespace RCompress.LZ.Checkpoint
open Credit

def observe (p : Limits) (r : Nat) (h : Bytes) (ts : List Token) : Option (Bytes × Bytes) :=
  (decode p h ts).map (fun x => (x,retain r (h++x)))

def residual (r : Nat) (ts : List Token) := r-(Credit.bill ts).size

variable {p : Limits} {h g x : Bytes} {ts : List Token} {r : Nat}

theorem cancel (h g x : Bytes) (r : Nat) :
    retain r (h++x) = retain r (g++x) ↔ retain (r-x.length) h = retain (r-x.length) g := by
  rw [suffix,suffix]
  exact ⟨List.append_cancel_right,fun e => congrArg (· ++ retain r x) e⟩

theorem outcome (ok : Expands p h ts x) (r : Nat) (g : Bytes) :
    observe p r h ts = observe p r g ts ↔
    Expands p g ts x ∧ retain (residual r ts) h = retain (residual r ts) g := by
  rw [observe,observe,decode_iff.mpr ok,Option.map_some,residual,count ok]
  cases z : decode p g ts with
  | none => simp [← decode_iff,z]
  | some y =>
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,← decode_iff,z]
    constructor
    · rintro ⟨rfl,e⟩
      exact ⟨rfl,(cancel ..).mp e⟩
    · rintro ⟨e,s⟩
      cases e
      exact ⟨rfl,(cancel ..).mpr s⟩

theorem required (ok : Expands p h ts x) (r : Nat) (g : Bytes) :
    observe p r h ts = observe p r g ts ↔
      ((Credit.bill ts).seed ≤ g.length ∧ Agree (Touches ts) h g) ∧
        retain (residual r ts) h = retain (residual r ts) g := by
  rw [outcome ok,same_iff ok]

theorem literalGap :
    decode ⟨2,3,258⟩ [23] [.lit 0] = decode ⟨2,3,258⟩ [24] [.lit 0] ∧
    observe ⟨2,3,258⟩ 2 [23] [.lit 0] ≠ observe ⟨2,3,258⟩ 2 [24] [.lit 0] := by decide

end RCompress.LZ.Checkpoint
