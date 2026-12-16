import RCompress.Formats.Deflate.Learned.DistanceMaximum
import RCompress.Formats.Deflate.Learned.LearnedPolicy
import RCompress.Formats.Deflate.JointSaturation

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic

namespace Skyline

def Live (b : Books) (d : Nat) :=
  1 ≤ d ∧ d ≤ 32768 ∧ 0 < width b (symbol d)
instance (b : Books) (d : Nat) : Decidable (Live b d) := by unfold Live;infer_instance

def fee (b : Books) (d : Nat) := charge b (symbol d)

def Beats (b : Books) (w d e : Nat) := fee b d ≤ fee b e ∧ min w e ≤ min w d
instance (b : Books) (w d e : Nat) : Decidable (Beats b w d e) := by
  unfold Beats;infer_instance

variable {b : Books} {d e k w c n : Nat}

theorem Live.active (ok : Live b d) : Active b (symbol d) :=
  ⟨distance_range ok.1 ok.2.1,ok.2.2⟩

theorem Live.has (ok : Live b d) : Has b (fee b d) := ⟨_,ok.active,rfl⟩

theorem same_length (one : Live b d) (two : Live b e) (n z : Nat) :
    Reprice.fees b z (.copy d n) ≤ Reprice.fees b z (.copy e n) ↔
      fee b d ≤ fee b e := by
  rw [Reprice.fees,Reprice.price,Reprice.price,Nat.add_le_add_iff_left,
    raw one.active one.1 one.2.1,raw two.active two.1 two.2.1]
  exact Iff.rfl

theorem replace {book : Model} (r : Request) (wide : 0 < w) (length : 0 < n)
    (room : 2*w-2 ≤ c) (one : Live book.books d) (two : Live book.books e) :
    Replaces (book.tariff r) w c (.copy d n) (.copy e n) ↔ Beats book.books w d e := by
  rw [match_iff wide length one.1 two.1,Model.tariff,Joint.additive,Model.rate,
    same_length one two,Direct.saturation wide length one.1 two.1 room]
  exact Iff.rfl

theorem guarded {book : Model} (r : Request) (wide : 0 < w) (length : 0 < n)
    (room : 2*w-2 ≤ c) (one : Live book.books d) (two : Live book.books e)
    (present : 0 < PrefixCode.width book.books.literals (lengthSymbol n)) :
    Replaces (guardTariff book r) w c (.copy d n) (.copy e n) ↔ Beats book.books w d e := by
  have f : book.enabled (.copy d n) := decide_eq_true ⟨present,one.2.2⟩
  have g : book.enabled (.copy e n) := decide_eq_true ⟨present,two.2.2⟩
  rw [guardTariff,Gate.congruent f g]
  exact replace r wide length room one two

end Skyline
end RCompress.Deflate.Learned
