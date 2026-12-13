import RCompress.Core.Seen

namespace RCompress.RMQ

def requested (p : Plan) (ids : List Nat) (i : Nat) := p.aligned i ∧ i/p.group ∈ ids

/-- One entry per group ever filled. Ghost data in the refinement proof. -/
structure Ledger (p : Plan) (a : Bank) (f : Values) (start top : Nat) (ids : List Nat) : Prop where
  log : Seen p a f start top (requested p ids)
  unique : ids.Nodup
  small : ids ⊆ List.range ((top+1)/p.group)

variable {p : Plan} {a : Bank} {f g : Values} {i start top : Nat} {ids : List Nat}

theorem Ledger.bound (o : Ledger p a f start top ids) : ids.length ≤ (top+1)/p.group := by
  simpa using o.unique.length_le_of_subset o.small

theorem openLedger (p : Plan) (f : Values) (start top : Nat) :
    Ledger p (clear p top) f start top [] := by
  have h : requested p [] = fun _ => False := by funext i;simp [requested]
  exact ⟨by rw [h];exact empty ..,by simp,by simp⟩

theorem Ledger.descend (o : Ledger p a f (i+1) top ids)
    (same : ∀ j, i < j → j ≤ top → f j = g j) :
    Ledger p a g i top ids :=
  ⟨RMQ.descend o.log same,o.unique,o.small⟩

theorem Ledger.charged (o : Ledger p a f start top ids) (q : Query p start top i) :
    let next := if found p a i then ids else i/p.group :: ids
    Ledger p (fetch p a f i).1 f start top next ∧
    next.length = ids.length + (if found p a i then 0 else 1) := by
  have fresh := seen_again o.log q
  have eq := o.log.exact i q
  by_cases hit : found p a i
  · have ask := eq.mp hit
    have same : (fun j => j = i ∨ requested p ids j) = requested p ids := by
      funext j;apply propext
      exact ⟨fun h => h.elim (fun v => v.symm ▸ ask) id,Or.inr⟩
    rw [same] at fresh
    rw [ite_eq_left hit,ite_eq_left hit]
    exact ⟨⟨fresh,o.unique,o.small⟩,rfl⟩
  · have same : (fun j => j = i ∨ requested p ids j) = requested p (i/p.group::ids) := by
      funext j;apply propext
      simp only [requested,List.mem_cons]
      constructor
      · rintro (rfl|⟨h,m⟩)
        · exact ⟨q.aligned,.inl rfl⟩
        · exact ⟨h,.inr m⟩
      · rintro ⟨h,e|m⟩
        · left
          exact (Plan.base h).symm.trans ((congrArg (p.group*·) e).trans (Plan.base q.aligned))
        · exact .inr ⟨h,m⟩
    rw [same] at fresh
    rw [ite_eq_right hit,ite_eq_right hit]
    refine ⟨⟨fresh,List.nodup_cons.mpr ⟨fun mem => hit (eq.mpr ⟨q.aligned,mem⟩),o.unique⟩,?_⟩,rfl⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl | later
    · apply List.mem_range.mpr
      apply (Nat.le_div_iff_mul_le p.positive).mpr
      rw [Nat.succ_mul,Nat.mul_comm (i/p.group),Plan.base q.aligned]
      exact q.high
    exact o.small later

end RCompress.RMQ
