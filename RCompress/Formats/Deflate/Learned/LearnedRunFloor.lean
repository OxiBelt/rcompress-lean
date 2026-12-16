import RCompress.Formats.Deflate.Learned.LearnedRunLanes

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

def Fits (f : Bool) (w k j : Nat) :=
  lead f + 10*k ≤ j ∧ size f+k*(9*(w-1)) ≤ j*w

instance (f : Bool) (w k j : Nat) : Decidable (Fits f w k j) := by
  unfold Fits
  infer_instance

variable {f : Bool} {w k j : Nat} {ts : List Token}

theorem first_lower (wide : 0 < w)
    (src : Expands limits (history f) ts (zeros (size f))) (ok : Allowed ts) :
    lead f+10*count ts ≤ Period.cost w 1 ts := by
  cases f with
  | false => exact lower wide ok (Direct.start w) wide
  | true =>
    cases ts with
    | nil => cases src
    | cons t ts =>
      obtain ⟨first,_,step,_,_⟩ := expands_cons.mp src
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      rcases head with rfl|rfl
      · rw [Period.cost,Period.fold,List.foldl_cons,← Period.fold,Period.token,offer,
          ite_eq_right (show ¬(Direct.start w).used < w from Nat.lt_irrefl _),count]
        exact lower wide tail ⟨1,1⟩ (Nat.succ_pos _)
      · have impossible := step.2.2.2.1
        contradiction

theorem necessary {wire : Bytes} {bits : Nat}
    (wide : 0 < w) (ok : Physical (book f) (atWidth f w) wire ts bits j) :
    count ts ≤ 7 ∧ bits + count ts = 232 ∧ Fits f w (count ts) j := by
  obtain ⟨spell,ops,prog,us,sched,rfl⟩ := ok
  obtain ⟨valid,live⟩ := spell.legal
  have cap : Rebase.required ts ≤ 1 := prog.required_le
  have zero : ∀ u ∈ (atWidth f w).source, u = 0 :=
    fun _ seen => (List.mem_replicate.mp seen).2
  obtain ⟨allowed,small,price⟩ := mass valid zero live cap
    (Reprice.hard (atWidth f w).source)
  have total := spell.size.1.trans (Model.price live (atWidth f w)).symm
  change bits = Reprice.paid (table f) _ ts + (book f).fixed at total
  have fixed := (layout f).1
  have high : size f ≤ 71 := by cases f <;> decide
  have len : (atWidth f w).source.length = size f := List.length_replicate
  have paid : Period.cost w 1 ts ≤ us.length := Period.cheapest valid wide prog sched
  have lower := lane_bound wide valid allowed
  rw [len] at lower
  exact ⟨by omega,by omega,Nat.le_trans (first_lower wide valid allowed) paid,
    Nat.le_trans lower (Nat.mul_le_mul_right w paid)⟩

def floor (f : Bool) (w k : Nat) :=
  max (lead f+10*k) ((size f+k*(9*(w-1))+w-1)/w)

theorem floor_iff (wide : 0 < w) : floor f w k ≤ j ↔ Fits f w k j := by
  rw [floor,Fits,Nat.max_le]
  refine and_congr Iff.rfl ?_
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul wide,Nat.succ_mul j w]
  omega

end RCompress.Deflate.Learned.Run
