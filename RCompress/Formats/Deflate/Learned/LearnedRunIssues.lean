import RCompress.Formats.Deflate.Learned.LearnedRunWeight

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

def work (fresh : Bool) (k : Nat) := max 1 (lead fresh + 10*k)

theorem jump (w : Nat) (wide : 0 < w) (a : Carry) (positive : 0 < a.used) :
    Period.token w 1 a (.copy 1 10) = ⟨a.issued+10,1⟩ := by
  have free : Period.free w 1 a = 0 := by
    rw [Period.free,Nat.min_eq_right wide]
    omega
  have steady : Period.steady w 1 1 = 1 := Nat.min_eq_right wide
  simp [Period.token,Period.transfer,free,steady]
  <;> rfl

theorem lower {w : Nat} (wide : 0 < w) {ts : List Token} (ok : Allowed ts)
    (a : Carry) (positive : 0 < a.used) :
    a.issued+10*count ts ≤ (Period.fold w 1 a ts).issued := by
  induction ts generalizing a with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp ok
    rw [Period.fold,List.foldl_cons,← Period.fold]
    rcases one with rfl|rfl
    · rw [count,Period.token,offer]
      split
      · exact ih rest ⟨a.issued,a.used+1⟩ (Nat.succ_pos _)
      · have limit := ih rest ⟨a.issued+1,1⟩ (Nat.zero_lt_succ 0)
        dsimp only at limit
        omega
    · rw [count,jump w wide a positive]
      have limit := ih rest ⟨a.issued+10,1⟩ (Nat.zero_lt_succ 0)
      dsimp only at limit
      omega

theorem first {ts : List Token} (source : Expands limits [] ts (zeros (size true)))
    (ok : Allowed ts) :
    1+10*count ts ≤ Period.cost (size true) 1 ts := by
  cases ts with
  | nil => cases source
  | cons t ts =>
    obtain ⟨first,_,step,_,_⟩ := expands_cons.mp source
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rcases head with rfl|rfl
    · rw [Period.cost,Period.fold,List.foldl_cons,← Period.fold,count]
      exact lower (w := size true) (by decide) tail ⟨1,1⟩ (Nat.zero_lt_succ 0)
    · have impossible := step.2.2.2.1
      contradiction

theorem envelope {fresh : Bool} {wire : Bytes} {ts : List Token} {bits issues : Nat}
    (ok : Physical (book fresh) (query fresh) wire ts bits issues) :
    count ts ≤ 7 ∧ bits + count ts = 232 ∧ work fresh (count ts) ≤ issues := by
  obtain ⟨allowed,cap,fee⟩ := cost ok
  refine ⟨cap,fee,Nat.max_le.mpr ⟨?_,?_⟩⟩
  · have feasible : BitPrice (book fresh) (query fresh) (query fresh).work.domain
        (bits,issues) := ⟨_,_,ok.1.legal.1,ok⟩
    have yes : size fresh ≤ issues*(query fresh).width := by
      have seen := (issue_bounds feasible).2
      have eq : (query fresh).source.length = size fresh := List.length_replicate
      rw [eq] at seen
      exact seen
    cases issues with
    | zero => rw [Nat.zero_mul] at yes;unfold size at yes;omega
    | succ n => exact Nat.succ_pos _
  · obtain ⟨spell,_,prog,_,sched,rfl⟩ := ok
    have le := Period.cheapest spell.legal.1 (layout fresh).2.2.2 prog sched
    rw [(layout fresh).2.1] at le
    apply Nat.le_trans _ le
    cases fresh with
    | false =>
      exact lower (w := size false) (by decide) allowed (start (size false)) (by decide)
    | true => exact first spell.legal.1 allowed

end RCompress.Deflate.Learned.Run
