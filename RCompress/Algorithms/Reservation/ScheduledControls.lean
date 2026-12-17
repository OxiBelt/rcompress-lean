import RCompress.Algorithms.Reservation.ScheduledCuts
import RCompress.Algorithms.Reservation.SplitCosts

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

variable {p : Limits} {a b : History} {h out : Bytes} {plan : List Nat}
    {parts : List (List Token)} {k left : Nat}

theorem boundaries (ok : Holds a p.window plan h)
    (done : sequence p a k parts = .ok (out,b,left)) :
    ∃ xs : Chunks, xs.length = parts.length ∧ flatten xs = out ∧ pushAll a xs = b := by
  induction parts generalizing a h out k with
  | nil =>
    rw [sequence] at done
    cases done
    exact ⟨[],rfl,rfl,rfl⟩
  | cons ts rest ih =>
    rw [sequence] at done
    split at done
    next => contradiction
    next data mid credit run =>
      split at done
      next => contradiction
      next ys c remaining finish =>
        cases done
        have step := (continues ok run).1
        obtain ⟨chunks,count,bytes,state⟩ := ih step finish
        have eq := (succeeds ok).mp run
        refine ⟨data.toArray::chunks,by simp [count],?_,?_⟩
        · rw [← bytes];simp [flatten]
        · rw [← state,eq.2.2.1];rfl

theorem resource {q : Budget} (valid : Valid q p.window plan)
    (ok : Holds a p.window plan h) (done : sequence p a k parts = .ok (out,b,left)) :
    let n := min p.window (h.length+out.length)
    ∃ xs : Chunks, flatten xs = out ∧ pushAll a xs = b ∧
      a.control.bill.writes + (cost a xs).slots ≤ (atDemand n plan).writes ∧
      (cost a xs).requests ≤ (cost a xs).slots + out.length ∧
      (cost a xs).peak ≤ (atDemand n plan).peak ∧
      (n = 0 ∨ (atDemand n plan).within (q.cap n)) := by
  intro n
  obtain ⟨xs,_,bytes,state⟩ := boundaries ok done
  have after := (preserved ok done).charge
  rw [List.length_append] at after
  have bill := total ok xs
  dsimp only at bill
  rw [state,after,bytes] at bill
  refine ⟨xs,bytes,state,bill.1,bill.2.1,bill.2.2,?_⟩
  exact (Nat.eq_zero_or_pos n).imp_right (fun pos => valid.2 _ pos (Nat.min_le_left ..))

end Batch

end Buffer

end RCompress.LZ.Reservation
