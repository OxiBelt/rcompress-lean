import RCompress.Algorithms.Reservation.SupportWitness

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def check (q : Point) (rows : List Point) : Bool :=
  (endpoints q rows).any fun a =>
    0 < a.1+a.2 && rows.all (fun z => decide (prefers a q z))

theorem enough {a b : Weights} {q : Point} {rows : List Point}
    (live : 0 < b.1+b.2) (best : ∀ z ∈ rows, prefers b q z)
    (le : prior a b) (lower : ∀ z ∈ rows, z.writes < q.writes → prior (turn q z) a) :
    ∀ z ∈ rows, prefers a q z := by
  intro z mem
  have bWins := best z mem
  rcases Nat.lt_or_ge z.writes q.writes with strict|later
  · exact (left a (Nat.le_of_lt strict) (opposing live bWins strict)).mpr (lower z mem strict)
  rcases Nat.le_total z.excess q.excess with gain|both
  · have bound := (right b later gain).mp bWins
    exact (right a later gain).mpr (ordered le bound live)
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ later) (Nat.mul_le_mul_left _ both)

theorem checked (q : Point) (rows : List Point) :
    check q rows ↔ ∃ a : Weights, 0 < a.1+a.2 ∧ ∀ z ∈ rows, prefers a q z := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨a,_,yes⟩
    exact ⟨a,yes⟩
  · rintro ⟨b,pos,supports⟩
    obtain ⟨a,mem,live,le,lower⟩ := maximumLower pos supports
    exact ⟨a,mem,live,enough pos supports le lower⟩

theorem exactSupport (v : Nat) (q : Point) :
    check q (profile v) ↔ Supported v q := by
  rw [checked]
  exact ⟨fun ⟨a,ok⟩ => ⟨a.1,a.2,ok⟩,fun ⟨x,y,ok⟩ => ⟨(x,y),ok⟩⟩

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
