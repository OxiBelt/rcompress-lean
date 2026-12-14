import RCompress.Core.PeakSchedule

/-!
A pair of choices contributes at most one positive step.
Charge the cheapest cost plus a penalty while the larger
alternative is still unavailable. This avoids signed totals.
-/
namespace RCompress.SeriesCost.Events

structure Drop where
  peak : Nat
  amount : Nat
  deriving Repr, DecidableEq, Inhabited

structure Summary where
  low : Nat
  base : Nat
  events : List Drop
  deriving Repr, DecidableEq

def unpaid (w : Nat) (e : Drop) := if w < e.peak then e.amount else 0
def debt (es : List Drop) (w : Nat) := (es.map (unpaid w)).sum
def quote (s : Summary) (w : Nat) := s.base + debt s.events w

def merge (s t : Summary) : Summary :=
  ⟨max s.low t.low,s.base+t.base,s.events ++ t.events⟩

theorem add (s t : Summary) (w : Nat) :
    quote (merge s t) w = quote s w + quote t w := by
  simp only [quote,debt,merge,List.map_append,List.sum_append]
  omega

def ordered (a b : Bill) : Summary :=
  ⟨a.peak,min a.bytes b.bytes,[⟨b.peak,a.bytes-b.bytes⟩]⟩

variable {α : Type}

def row (price : α → Bill) : List α → Option Summary
  | [x] => some ⟨(price x).peak,(price x).bytes,[]⟩
  | [x,y] =>
    let a := price x
    let b := price y
    if a.peak ≤ b.peak then some (ordered a b) else some (ordered b a)
  | _ => none

def build (price : α → Bill) : List (List α) → Option Summary
  | [] => some ⟨0,0,[]⟩
  | xs :: xss => do
    let s ← row price xs
    let t ← build price xss
    return merge s t

variable {price : α → Bill} {xs : List α} {rows : List (List α)} {s : Summary}

def Priced (price : α → Bill) (xs : List α) (s : Summary) :=
  (∀ w, s.low ≤ w → ∃ x, Eligible price w xs x ∧ (price x).bytes = quote s w) ∧
  (∀ w x, Eligible price w xs x → s.low ≤ w ∧ quote s w ≤ (price x).bytes)

theorem same {ys : List α} (ok : Priced price xs s) (eq : ∀ x, x ∈ xs ↔ x ∈ ys) :
    Priced price ys s := by
  simpa only [Priced,Eligible,eq] using ok

theorem priced_pair {x y : α} (le : (price x).peak ≤ (price y).peak) :
    Priced price [x,y] (ordered (price x) (price y)) := by
  simp only [Priced,Eligible,quote,debt,unpaid,ordered,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro w room
    split
    next => exact ⟨x,⟨.inl rfl,room⟩,by omega⟩
    next available =>
      by_cases lower : (price x).bytes ≤ (price y).bytes
      · exact ⟨x,⟨.inl rfl,room⟩,by omega⟩
      · exact ⟨y,⟨.inr rfl,by omega⟩,by omega⟩
  · rintro w z ⟨rfl|rfl,room⟩ <;> split <;> omega

theorem row_ok (e : row price xs = some s) : Priced price xs s ∧ s.events.length ≤ 1 := by
  rcases xs with _|⟨x,_|⟨y,_|_⟩⟩
  · contradiction
  · cases e
    exact ⟨by simp [Priced,Eligible,quote,debt]; exact fun _ h => ⟨_,⟨rfl,h⟩,rfl⟩,by simp⟩
  · rw [row] at e
    split at e
    next le => cases e; exact ⟨priced_pair le,Nat.le_refl _⟩
    next gt =>
      cases e
      exact ⟨same (priced_pair (Nat.le_of_not_ge gt)) (fun z => by simp [or_comm]),Nat.le_refl _⟩
  · contradiction

end RCompress.SeriesCost.Events
