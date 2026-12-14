import RCompress.Cost.DirectorySample

namespace RCompress.Container.Access.Cache

/-- Requested prefix union for a complete scan. Widths refer to
    the original entry spellings, not re-encoded addresses. -/
inductive Charge : List Row → Bytes → Nat → Prop where
  | nil : Charge [] [] 0
  | cons {r rs bs tail cost} : Item r bs → Charge rs tail cost →
      Charge (r::rs) (bs++tail) (min 38 bs.length+cost)

variable {rs : List Row} {xs : Bytes} {cost k fuel : Nat} {s : Region} {c : Bytes}

theorem defined (valid : Items rs xs) : ∃ n, Charge rs xs n := by
  induction valid with
  | nil => exact ⟨0,.nil⟩
  | cons head _ ih =>
    obtain ⟨_,ok⟩ := ih
    exact ⟨_,.cons head ok⟩

theorem total (bill : Charge rs xs cost) (input : s.bytes = xs) (fit : volume rs ≤ k)
    (ok : Ready s c) (enough : s.count ≤ 5*fuel) (acc : Nat) :
    (walk fuel s k c acc).2+c.length = acc+cost := by
  induction bill generalizing fuel s c k acc with
  | nil =>
    have len : s.count = 0 := by rw [← Region.count_eq,input];rfl
    have := charge ok
    have zero : c.length = 0 := by omega
    cases fuel <;> simp [walk,len,zero]
  | @cons r rs head tail due item _ ih =>
    have hit : quoteEntry s = some (r.charge,head.length) := quote_ok ⟨_,_,item,rfl,input⟩
    have move := positive hit
    have size := charged_extent hit
    rw [volume_cons] at fit
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [walk,ite_eq_right (by omega : s.count ≠ 0)]
      dsimp only
      rw [show c++load s c = fill s c by rfl,restore ok,hit]
      dsimp only
      rw [ite_eq_left (by omega : r.charge ≤ k)]
      have paid := ih (fuel := fuel) (Region.exact input).1 (by omega : volume rs ≤ k-r.charge)
        (later ok head.length) (by omega) (acc+(load s c).length)
      have cnt := charge ok
      have len : ((fill s c).drop head.length).length = min 38 s.count-head.length := by
        rw [List.length_drop,fill,List.length_append,cnt]
      omega

theorem cost_eq (bill : Charge rs s.bytes cost) (fit : volume rs ≤ k) :
    (run s k).2 = cost := by
  simpa [run] using total bill rfl fit (initial s) (fuel := (s.count+4)/5) (by omega) 0

end RCompress.Container.Access.Cache
