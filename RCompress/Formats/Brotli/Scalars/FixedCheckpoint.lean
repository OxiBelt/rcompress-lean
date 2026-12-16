import RCompress.Formats.Brotli.Scalars.AlignedSource

namespace RCompress.Brotli.Scalars

namespace Mask

def state (xs ys : Bytes) : Code := (scan true any xs ys).pack
def answer (s : Code) (u v : Bytes) := decide (scan true (unpack s) u v ≠ reject)

theorem resume {xs ys : Bytes} (ok : Aligned xs) (len : xs.length = ys.length)
    (u v : Bytes) :
    scan true (unpack (state xs ys)) u v = scan true any (xs++u) (ys++v) := by
  apply ext
  intro p
  rw [state,encodeDecode,steps,scanExact,matchesWire,scanExact,factor ok len]

theorem exactDecision {xs ys : Bytes} (ok : Aligned xs) (len : xs.length = ys.length)
    (u v : Bytes) :
    answer (state xs ys) u v ↔ ∃ p, wire true p (xs++u) = ys++v := by
  simp only [answer,decide_eq_true_eq,resume ok len,represents,scanExact]

theorem allCodes (a : Mask) : state a.input a.target = a.pack := by
  have full : scan true any a.input a.target = a := by
    apply ext
    intro p
    rw [scanExact]
    have eq := prefixTest a p [] []
    simpa only [List.append_nil,show wire true p [] = [] by
      rw [wire,applyUnits,ite_eq_left rfl],and_true] using eq
  rw [state,full]

/-- The lower-bound class sees just four source and four target
    bytes before a pause and exactly three more on resumption. -/
def Works {n : Nat} (save : Bytes → Bytes → Fin n) (finish : Fin n → Bytes → Bytes → Bool) :=
  ∀ xs ys, Aligned xs → xs.length = 4 → ys.length = 4 →
  ∀ u v : Bytes, u.length = 3 → v.length = 3 →
    (finish (save xs ys) u v ↔ ∃ p, wire true p (xs++u) = ys++v)

theorem achieves : Works state answer := by
  intro xs ys h x y u v _ _
  exact exactDecision h (x.trans y.symm) u v

end Mask

end RCompress.Brotli.Scalars
