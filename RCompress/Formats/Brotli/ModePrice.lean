import RCompress.Formats.Brotli.ChangeMode
import RCompress.Algorithms.PhaseLanes

namespace RCompress.Brotli.Bridge
open Wire PhaseMap

def Recipe.size (n : Nat) : Recipe → Nat
  | .short ids _ => 4 + ids.length*alphabetBits n + if ids.length = 4 then 1 else 0
  | .long _ raw => 2+raw.length

theorem Recipe.size_eq (plan : Recipe) (n : Nat) : plan.size n = (plan.emit n).length := by
  cases plan with
  | long => simp [size,emit]
  | short ids skew =>
    simp only [size,emit,simpleBits,List.length_append,low_length,putFields_len]
    split <;> simp <;> omega

def Transfer.size (p : Transfer) (b : Bool) :=
  p.fixed.length + (p.plans.map (Recipe.size (p.base.layout.count b))).sum

theorem Transfer.size_eq (p : Transfer) (b : Bool) : p.size b = (p.wire b).length := by
  simp only [size,wire,emitGroup,List.length_append,List.length_flatMap,← Recipe.size_eq]

def Row.effect (b : Bool) (row : Row) : Effect :=
  match row.data with
  | .empty => .linear row.tag.length
  | .aligned xs => alignAt row.tag.length (8*xs.length)
  | .coded p cmd => .linear (row.tag.length + p.size b + cmd.length)

theorem Row.finish (b : Bool) (row : Row) (pos : Nat) :
    (row.effect b).eval pos = pos+(row.bits b pos).length := by
  cases row with
  | mk tag body =>
    cases body with
    | empty => simp [effect,Effect.eval,bits,Section.bits]
    | aligned xs =>
      simp only [effect,align_eval,bits,Section.bits,List.length_append,List.length_replicate,
        unpack_length]
      omega
    | coded =>
      simp only [effect,Effect.eval,bits,Section.bits,List.length_append,Transfer.size_eq]
      omega

def effect (b : Bool) (rows : List Row) := fold (rows.map (Row.effect b))

theorem finish_rows (rows : List Row) (b : Bool) (pos : Nat) :
    (effect b rows).eval pos = pos+(render b pos rows).length := by
  induction rows generalizing pos with
  | nil => rfl
  | cons r rows ih =>
    rw [effect,List.map_cons,fold,compose,Row.finish,← effect,ih,render,
      List.length_append,Nat.add_assoc]

/-- Backward pass. At an aligned span, ignore the incoming phase
    and round up the already priced suffix. -/
def suffixPrice (b : Bool) : List Row → Nat
  | [] => 0
  | r::rs => (r.effect b).prepend (suffixPrice b rs)

theorem suffix_eq (rows : List Row) (b : Bool) :
    suffixPrice b rows = (effect b rows).key := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [suffixPrice,ih,effect,effect,List.map_cons,fold,Effect.key,Effect.key,prepend_compose]

def quoteBytes (w : Window) (rows : List Row) :=
  octets (w.wire.length+suffixPrice w.large rows)

theorem exact_quote (w : Window) (rows : List Row) :
    quoteBytes w rows = (serialize w rows).length := by
  rw [quoteBytes,suffix_eq,← terminal,finish_rows,serialize,pack_length,List.length_append]
  rfl

theorem balanced (rows : List Row) (b : Bool) :
    (parallel (rows.map (Row.effect b))).key = suffixPrice b rows := by
  rw [parallel_eq,suffix_eq]; rfl

end RCompress.Brotli.Bridge
