import RCompress.Cost.TagFloor
import RCompress.Cost.ModeGrowth

namespace RCompress.Brotli.Bridge.Spectrum
open Wire PhaseMap Resize

/-- Two change points in the three ordinary WBITS lengths. -/
def band (k : Nat) : Nat :=
  if k%8 ≤ 1 then 0 else if k%8 ≤ 4 then 1 else 2

def id (k : Nat) := 3*(k/8)+band k

def observable (i : Nat) :=
  i%3 = 2 ∨ (i%3 = 1 ∧ (i/3 = 0 ∨ 4 ≤ i/3)) ∨ (i%3 = 0 ∧ 9 ≤ i/3)

instance (i : Nat) : Decidable (observable i) := by unfold observable;infer_instance

def answer (i w : Nat) := i/3 + 1 +
  if (w = 4 ∧ i%3 = 2) ∨ (w = 7 ∧ i%3 ≠ 0) then 1 else 0

def tag (rs : List Row) := id (suffixPrice false rs)

variable {i k w : Nat} {e : Environment} {h out : History} {last : Bool} {r : Row}
  {rs : List Row} {ss : List Site}

theorem exact (k : Nat) (width : w = 1 ∨ w = 4 ∨ w = 7) :
    answer (id k) w = octets (w+k) := by
  unfold answer id band octets
  repeat' first | omega | split

theorem equivalent {a b : Nat} :
    id a = id b ↔ ∀ w, w = 1 ∨ w = 4 ∨ w = 7 → octets (w+a) = octets (w+b) := by
  constructor
  · intro eq w ok
    rw [← exact _ ok,← exact _ ok,eq]
  · intro same
    have one := same 1 (by simp)
    have four := same 4 (by simp)
    have seven := same 7 (by simp)
    unfold octets at one four seven
    unfold id band
    repeat' first | omega | split

theorem answer_id (rs : List Row) {win : Window} {shared : Bool}
    (ok : win.Valid shared) (mode : win.large = false) :
    answer (tag rs) win.wire.length = (serialize win rs).length := by
  rw [tag,exact _ (ordinary_width ok mode),← exact_quote,quoteBytes,mode]

theorem shape (head : Block e h last out r ss)
    (tail : last = false → 2 ≤ k) (endAt : last = true → k = 0) :
    let z := (r.effect false).prepend k
    2 ≤ z ∧ observable (id z) := by
  cases head with
  | @part head bits _ sec _ start ok =>
    have f := Limit.Floor.tag start
    generalize head.kind = kind at f ok
    cases ok with
    | empty =>
      obtain ⟨lastTag,len⟩ := f
      rw [endAt lastTag]
      simp only [Row.effect,before_linear,len]
      decide
    | skip _ =>
      change bits.length%8 = 6 ∨ bits.length%8 = 7 at f
      simp only [Row.effect,before_align,up,observable,id,band]
      repeat' first | omega | split
    | @raw n data len =>
      obtain ⟨lastTag,pos,small⟩ := f
      have minTail := tail lastTag
      simp only [Row.effect,before_align,len,up,observable,id,band]
      repeat' first | omega | split
    | @coded n p output cmds sites yes _ =>
      have seen := (checked (read_both yes false)).2.1
      have price := Limit.Floor.minimum (Grammar.run_append _ seen [])
      rw [List.append_nil,List.length_nil] at price
      change 20 ≤ bits.length at f
      simp only [Row.effect,before_linear,Transfer.size_eq,observable,id,band]
      repeat' first | omega | split

theorem attainable (ok : Program e h out rs ss) :
    2 ≤ suffixPrice false rs ∧ observable (tag rs) := by
  unfold tag
  induction ok with
  | last head =>
    rw [suffixPrice,suffixPrice]
    exact shape head (by simp) (fun _ => rfl)
  | more head _ ih =>
    rw [suffixPrice]
    exact shape head (fun _ => ih.1) (by simp)

end RCompress.Brotli.Bridge.Spectrum
