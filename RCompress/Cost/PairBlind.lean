import RCompress.Algorithms.Periodic

namespace RCompress.LZ.Cuts

inductive Missing
  | before
  | after
  | residual
  deriving Repr, DecidableEq

def left (h : Bytes) := h.take 5
def middle (h : Bytes) := h.take 10

def view {α : Type} (meaning : Bytes → α) (m : Missing) (h : Bytes) :=
  match m with
  | .before => (meaning h,meaning (middle h))
  | .after => (meaning (left h),meaning (middle h))
  | .residual => (meaning (left h),meaning h)

def goal (h : Bytes) := h ++ periodic h 10 15

def Enough {α : Type} (meaning : Bytes → α) (m : Missing) : Prop :=
  ∃ f : α × α → α, ∀ h : Bytes, h.length = 15 → f (view meaning m h) = meaning (goal h)

theorem blind {α : Type} {meaning : Bytes → α} {m : Missing} {a b : Bytes}
    (ha : a.length = 15) (hb : b.length = 15) (same : view meaning m a = view meaning m b)
    (separate : meaning (goal a) ≠ meaning (goal b)) : ¬Enough meaning m := by
  rintro ⟨f,ok⟩
  exact separate ((ok a ha).symm.trans ((congrArg f same).trans (ok b hb)))

theorem allowed {h : Bytes} (len : h.length = 15) :
    Step ⟨32768,3,258⟩ h (.copy 10 15) (periodic h 10 15) :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,periodic_length,periodic_spec (by decide) (by omega)⟩

def zeros : Bytes := List.replicate 15 0

def replace (start : Nat) (xs : Bytes) : Bytes :=
  zeros.take start ++ xs ++ zeros.drop (start+xs.length)

end RCompress.LZ.Cuts
