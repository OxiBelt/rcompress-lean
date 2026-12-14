import RCompress.Formats.Brotli.ModePrice

namespace RCompress.Brotli.Bridge
open Wire PhaseMap Resize

def Row.coded (r : Row) :=
  match r.data with
  | .coded .. => 1
  | _ => 0

def count (rs : List Row) := (rs.map Row.coded).sum

variable {e : Environment} {h out : History} {last : Bool}
  {r : Row} {rs : List Row} {ss : List Site} {p q n : Nat}

theorem Block.prices (head : Block e h last out r ss) (low : p ≤ q)
    (diff : q ≤ p + 8*n) :
    (r.effect false).eval p ≤ (r.effect true).eval q ∧
    (r.effect true).eval q ≤ (r.effect false).eval p + 8*(n + 256*r.coded) := by
  cases head with
  | @part header _ _ _ _ _ data =>
    generalize header.kind = kind at data
    cases data with
    | empty =>
      simp only [Row.effect,Effect.eval,Row.coded];omega
    | skip _ | raw _ =>
      simp only [Row.effect,align_eval,padding,Row.coded];omega
    | coded ok _ =>
      have fee := Bridge.cost (checked ok).1
      simp only [Row.effect,Effect.eval,Row.coded,Transfer.size_eq];omega

theorem Program.prices (ok : Program e h out rs ss) (low : p ≤ q) (diff : q ≤ p+8*n) :
    (effect false rs).eval p ≤ (effect true rs).eval q ∧
    (effect true rs).eval q ≤ (effect false rs).eval p + 8*(n+256*count rs) := by
  induction ok generalizing p q n with
  | last head =>
    have step := head.prices low diff
    have idle (n : Nat) : (Effect.linear 0).eval n = n := rfl
    simp only [effect,List.map_singleton,fold,compose,idle]
    simpa only [count,List.map_singleton,List.sum_singleton] using step
  | more head _ ih =>
    have step := head.prices low diff
    have bound := ih step.1 step.2
    rw [effect,effect,List.map_cons,List.map_cons,fold,fold,compose,compose,← effect,← effect]
    simp only [count,List.map_cons,List.sum_cons] at bound ⊢
    omega

theorem ordinary_width {shared : Bool} {w : Window}
    (_ok : w.Valid shared) (ordinaryMode : w.large = false) :
    w.wire.length = 1 ∨ w.wire.length = 4 ∨ w.wire.length = 7 := by
  simp only [Window.wire,ordinaryMode,Bool.false_eq_true,↓reduceIte]
  split
  · exact .inl rfl
  split
  · exact .inr (.inr rfl)
  split <;> simp

theorem large_width {w : Window} (extendedMode : w.large = true) :
    w.wire.length = 14 := by simp [Window.wire,extendedMode]

theorem Program.envelope (ok : Program e h out rs ss)
    {a b : Window} {shared : Bool} (valid : a.Valid shared)
    (base : a.large = false) (large : b.large = true) :
    (serialize a rs).length ≤ (serialize b rs).length ∧
      (serialize b rs).length ≤ (serialize a rs).length + 2 + 256*count rs := by
  have small := ordinary_width valid base
  have wide := large_width large
  have chain := ok.prices (p := a.wire.length) (q := b.wire.length) (n := 2)
    (by omega) (by omega)
  rw [← exact_quote,← exact_quote,quoteBytes,quoteBytes,base,large,suffix_eq,suffix_eq,
    ← terminal,← terminal]
  unfold octets
  omega

end RCompress.Brotli.Bridge
