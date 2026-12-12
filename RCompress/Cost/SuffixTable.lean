import RCompress.Formats.Deflate.Interval

namespace RCompress.Deflate.Shortest
open LZ Bellman Wire

theorem unit_bound {t : Token} (ok : permitted fixedLL fixedD (some t)) :
    fixedPrice t ≤ 9*t.size := by
  have limit := Packed.token_bits ok
  cases t with
  | lit b =>
    change symbolWidth b.toNat ≤ 9
    unfold symbolWidth
    split <;> (repeat' first | omega | split)
  | copy d n =>
    have lo := ok.1
    have hi := ok.2.2.2.1
    by_cases short : n = 3
    · subst n
      obtain ⟨cell,idx,_⟩ := Band.locate distances_valid ok.2.2.1 (by omega)
      have cap : offsets.all (fun x => decide (x.width ≤ 13)) = true := by decide +kernel
      have w : cell.width ≤ 13 := of_decide_eq_true (List.all_eq_true.mp cap _
        (List.mem_of_getElem? idx))
      change 7 + 0 + 5 + (Band.selected offsets d).width ≤ 9*3
      rw [Band.selected_at idx]
      omega
    · change fixedPrice _ ≤ 9*n
      omega

theorem payload_bound {h xs : Bytes} {ts : List Token}
    (ok : Expands limits h ts xs) : sum fixedPrice ts ≤ 9*xs.length := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons step _ ih =>
    have upper := unit_bound (fixed_permitted step)
    rw [sum_cons,List.length_append,step.size]
    omega

theorem candidate_bound {slots depth : Nat} {a : Buffer}
    {table : View} (cert : Certificate (Graph.indexed limits a slots depth) fixedPrice table 0)
    {t : Token} {i : Nat} (ok : Edge limits a i t) :
    offer fixedPrice (costs table) i t ≤ 9*(a.size-i) := by
  have step := ok.move
  have upper := unit_bound (fixed_permitted ok)
  have path := Graph.legal_route (route cert (i+t.size))
  have bound := payload_bound path
  change sum fixedPrice _ ≤ 9*(remaining a (i+t.size)).length at bound
  rw [remaining_length,price cert _ step.2] at bound
  unfold offer costs
  omega

/-- A narrower global ceiling applies to valid payload prices. Add
    the ten fixed framing bits separately, before byte rounding. -/
theorem bytes_bound {h xs : Bytes} {slots depth : Nat} (solver : SolverFor h xs slots depth) :
    (write solver).length ≤ (9*xs.length+17)/8 := by
  have := payload_bound (valid solver)
  rw [write_size,total]
  omega

theorem narrow {slots depth : Nat} {a : Buffer} {table : View}
    (cert : Certificate (Graph.indexed limits a slots depth) fixedPrice table 0)
    {t : Token} {i : Nat} (ok : Edge limits a i t) (fit : a.size-i ≤ 477218588) :
    offer fixedPrice (costs table) i t < 2^32 := by
  have := candidate_bound cert ok;omega

theorem rows {slots depth : Nat} {h xs : Bytes} (solver : SolverFor h xs slots depth) :
    (build solver).size = h.length + xs.length + 1 := by
  rw [(certified solver).1]
  simp [graph,Graph.indexed]

end RCompress.Deflate.Shortest
