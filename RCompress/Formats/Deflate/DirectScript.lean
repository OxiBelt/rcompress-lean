import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Dynamic.Script
open Wire PrefixCode

def applyRuns (m : Metadata) (prev : Option Nat) : List Run → Option (List Nat)
  | [] => some []
  | r::rs => do
    if 0 < width (scatter m.fields) r.symbol ∧ r.enabled prev ∧
        r.extra < 2^countBits r.symbol then
      let w := r.value prev
      let tail ← applyRuns m (some w) rs
      return List.replicate r.count w ++ tail
    else none

def write (m : Metadata) (rs : List Run) := rs.flatMap (fun r => r.bits m.alphabet)

def price (m : Metadata) (rs : List Run) :=
  (rs.map (fun r => width (scatter m.fields) r.symbol + countBits r.symbol)).sum

theorem applies {m : Metadata} {prev : Option Nat} {xs : List Nat} {rs : List Run}
    (got : applyRuns m prev rs = some xs) : Widths m.alphabet prev xs (write m rs) := by
  induction rs generalizing xs prev with
  | nil => cases got;exact .done _
  | cons r rs ih =>
    rw [applyRuns] at got
    split at got
    next valid =>
      obtain ⟨_,hit,done⟩ := Option.bind_eq_some_iff.mp got
      cases done
      have ok : r.Valid m.alphabet prev := valid
      exact .step (Run.spec ok) (ih hit)
    next => contradiction

theorem priced (m : Metadata) (rs : List Run) : (write m rs).length = price m rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have eq : (m.alphabet.word r.symbol).length = width (scatter m.fields) r.symbol :=
      book_size ..
    simp only [write,List.flatMap_cons,Run.bits,List.length_append,low_length,eq,
      price,List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg (_+·) ih

end RCompress.Deflate.Dynamic.Script
