import RCompress.Cost.ClientPrices

namespace RCompress.Brotli.Common
open Retention

variable {d c z : Nat} {xs : List Client} {x : Client} {m : Use}

def Client.load (x : Client) (c : Nat) := size (x.choose c)

theorem Client.growth (ok : x.Valid d) (a : x.Has d c) (b : x.Has d z)
    (lt : c < z) :
    x.load c ≤ x.load z ∧ (x.load c = x.load z ↔ x.noWords) := by
  by_cases empty : x.noWords
  · simp [load,choose,empty]
  · have lower := (Client.least ok a).1.2.1
    have h := Client.strict ok empty a b lt
    have rise : x.load c < x.load z :=
      Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h ((Retention.compare lower).mp e))
    exact ⟨Nat.le_of_lt rise,iff_of_false (Nat.ne_of_lt rise) empty⟩

theorem next (x : Client) (xs : List Client) (c : Nat) (m : Use) :
    price (x::xs) m c = m.add (x.load c) (price xs m c) := rfl

/-- The first possible plateau is the only one. After a strict
    increase, a client with a static address sets the price and
    becomes strictly more expensive at every further feasible cut. -/
theorem curve (ok : Valid d xs) (a : Supports d c xs)
    (b : Supports d z xs) (lt : c < z) (m : Use) :
    price xs m c ≤ price xs m z ∧
    (price xs m c = price xs m z → price xs m 0 = price xs m z) ∧
    (m = .concurrent → price xs m c = price xs m z → ∀ x ∈ xs, x.noWords) := by
  induction xs generalizing c z with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨e,f⟩ := cons.mp a
    obtain ⟨g,h⟩ := cons.mp b
    obtain ⟨one,equal⟩ := Client.growth head e g lt
    obtain ⟨two,back,all⟩ := ih tail f h lt
    have prev : price xs m 0 ≤ price xs m c := by
      by_cases zero : c = 0
      · subst c; exact Nat.le_refl _
      · exact (ih tail (empty_cut tail) f (by omega)).1
    have old := Client.growth head (Client.zero head) g (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    rw [next,next,next,List.forall_mem_cons]
    cases m <;> simp only [Use.add] at * <;> grind

end RCompress.Brotli.Common
