import RCompress.Formats.Brotli.Snapshots.Order.ThreeRequired

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Witness

variable {g : Search}

theorem mustAsk (ok : specimen.Good 9 g) :
    ((specimen.schedule 9 2).run g).trace = [.sum,.body,.two] := by
  obtain ⟨l,r,_⟩ := forced ok
  rw [Family.exactTrace]
  simp only [l,r]
  have ask : (Point.mk 62 0).another 2 specimen.terminal.length (bits 9) := by decide +kernel
  have third : (Point.mk 62 0).refineGap ⟨60,4⟩ 2 specimen.terminal.length specimen.pages :=
    by decide +kernel
  rw [ite_eq_left ask,ite_eq_left third]

theorem physicalGap (ok : specimen.Good 9 g) :
    emitted 2 row (g .sum) = 137 ∧ emitted 2 row (g .body) = 137 ∧
    emitted 2 row (g .two) = 136 := by
  obtain ⟨l,r,c⟩ := forced ok
  simp only [emitted,physical (by decide : 0 < 2),split,Family.price,l,r,c]
  decide +kernel

theorem exactRun (v : Policy) :
    ∃ a, orderFor v 9 2 row = some a ∧ a.trace = [.sum,.body,.two] ∧
      emitted 2 row a.order = 136 ∧
      ∀ order, order.Perm (List.range 9) → 136 ≤ emitted 2 row order := by
  have len : row.length ≤ 32768 := by rw [length.1];decide
  have pos : 0 < 2 := by decide
  have few : 9 ≤ 16 := by decide
  have got : orderFor v 9 2 row = some (specimen.search v.rates v.hint v.cap 9 2) := by
    rw [orderFor,ite_eq_left (fits pos few len),split]
  have room : specimen.Room := split ▸ ready pos len
  have ok := Family.prepared valid room few v.rates v.hint v.cap
  have opt := (sound admitted got).2
  rw [split] at opt
  have all (o : List Nat) (p : o.Perm (List.range 9)) : 136 ≤ emitted 2 row o := by
    rw [←actual.2.1,emitted,emitted,physical pos,physical pos,split]
    exact cheapest.2 o p
  refine ⟨_,got,mustAsk ok,?_,all⟩
  have le := encoded admitted got _ orders.2.1
  exact Nat.le_antisymm (Nat.le_trans le (Nat.le_of_eq actual.2.1)) (all _ opt.1)

end Witness

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
