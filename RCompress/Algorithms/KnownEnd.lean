import RCompress.Cost.KnownTail

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

structure End where
  k : Nat
  prior : Bool
  width : Nat
  deriving DecidableEq, Repr, BEq

def End.read (e : End) (ts : List Token) :=
  ts.length + 1 < e.k ||
    (ts.length + 1 == e.k && (e.prior || ts.any isLit)) ||
    (ts.length == e.k && extra ts < e.width)

def rawEnd (s : Meter) (p : Nat) : End :=
  if reply s p then ⟨horizon s,has s,allowance s p⟩ else ⟨0,false,0⟩

theorem predicts {s : Meter} (ok : Form s) (low : ¬ strong s) (p : Nat) (ts : List Token) :
    (rawEnd s p).read ts = reply (consume s ts) p := by
  rw [rawEnd]
  split
  next yes =>
    apply Bool.eq_iff_iff.mpr
    simp only [End.read,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rcases Nat.lt_trichotomy ts.length (horizon s) with a|a|a
    · rw [previous ok yes a]
      by_cases b : ts.length+1 = horizon s
      · simp [b,show ts.length ≠ horizon s by omega]
      · simp [show ts.length+1 < horizon s by omega]
    · rw [border ok low a];simp [a];omega
    · rw [late ok low p a]
      simp [show ¬ts.length+1 < horizon s by omega,show ts.length+1 ≠ horizon s by omega,
        show ts.length ≠ horizon s by omega]
  next no =>
    rw [miss ok (Bool.eq_false_iff.mpr no)]
    simp [End.read]

def End.finish (e : End) :=
  if e.k = 1 ∧ 2 ≤ e.width then End.mk 2 false 0 else e

theorem singleton (x : Token) {m : Nat} (lo : 2 ≤ m) (hi : m ≤ 3) :
    extra [x] < m ↔ isLit x := by
  have b := coarse x
  simp only [extra,total,List.map_singleton,List.sum_singleton,List.length_singleton]
  cases h : isLit x <;> simp [h] at b ⊢ <;> omega

theorem normalize (e : End) (yes : e.k = 1 → e.prior) (cap : e.width ≤ 3)
    (ts : List Token) : e.finish.read ts = e.read ts := by
  rw [End.finish]
  split
  next edge =>
    have h := yes edge.1
    cases ts with
    | nil => simp [End.read,edge.1,h]
    | cons t ts =>
      cases ts with
      | nil => simp [End.read,edge.1,singleton t edge.2 cap]
      | cons => simp [End.read,edge.1]
  next => rfl

def stop (s : Meter) (p : Nat) := (rawEnd s p).finish

theorem answer {s : Meter} (ok : Form s) (low : ¬strong s) (p : Nat) (ts : List Token) :
    (stop s p).read ts = reply (consume s ts) p := by
  have yes : (rawEnd s p).k = 1 → (rawEnd s p).prior := by
    rw [rawEnd];split <;> simp [has,horizon] <;> omega
  have cap : (rawEnd s p).width ≤ 3 := by
    rw [rawEnd];split
    next => exact bound ok low _
    next => decide
  rw [stop,normalize _ yes cap,predicts ok low]

end RCompress.Deflate.Screen.Residual.Known
