import RCompress.Cost.RunPay

namespace RCompress.Brotli.Run

/-- Only a repeat of this same width can inherit a cumulative amount. -/
def outstanding (r : Repetition) (w : Nat) :=
  if w = 0 ∨ w = r.nonzero then old r (tag w) else 0

inductive Previous (rad : Nat) : Nat → Nat → Prop where
  | empty : Previous rad 0 0
  | chain {ds n} : Digits rad ds n → Previous rad n ds.length

inductive Counts (w : Nat) : List Op → Nat → Nat → Prop where
  | nil : Counts w [] 0 0
  | direct {a ops l k} : a.symbol = w → Counts w ops l k → Counts w (a::ops) (l+1) k
  | chain {a ops l k} : a.symbol = tag w → Counts w ops l k → Counts w (a::ops) l (k+1)

variable {r t : Repetition} {w n k m l i rad : Nat} {a : Op} {ops : List Op}

theorem Previous.add (p : Previous rad m i) (mix : Mix rad n l k) :
    Mix rad (m+n) l (i+k) := by
  cases p with
  | empty => simpa using mix
  | chain part => exact .chain part mix

theorem Previous.push (p : Previous rad m i) {x : Nat} (ok : x < rad) :
    Previous rad (rad*(m-2)+3+x) (i+1) := by
  cases p with
  | empty =>
    have eq : rad*(0-2)+3+x = 3+x := by simp
    rw [eq];exact .chain (.first ok)
  | chain ds =>
    have h := Previous.chain (Digits.more ds ok)
    rwa [List.length_append,List.length_singleton] at h

theorem nothing (good : fresh r w) : outstanding r w = 0 := by
    rw [outstanding]
    split
    next same =>
      by_cases z : w = 0
      · have other := good.1 z
        simp [old,tag,z,Ne.symm other]
      · have other := good.2 (same.resolve_left z)
        simp [old,tag,z,Ne.symm other]
    next => rfl

theorem fresh_start (good : fresh r w) : Previous (radix (tag w)) (outstanding r w) 0 := by
  rw [nothing good];exact .empty

theorem classify (ok : a.Valid) (remember : 0 < r.nonzero) (word : (a.effect r).width = w) :
    0 < (a.effect r).next.nonzero ∧
    ((a.symbol = w ∧ (a.effect r).count = 1 ∧ outstanding (a.effect r).next w = 0) ∨
      (a.symbol = tag w ∧ minimum r.nonzero w = 0 ∧ a.extra < radix (tag w) ∧
        outstanding (a.effect r).next w = outstanding r w + (a.effect r).count ∧
        outstanding (a.effect r).next w =
          radix (tag w)*(outstanding r w-2)+3+a.extra)) := by
  by_cases direct : a.symbol < 16
  · have eq : a.symbol = w := by simpa [Op.effect,extend,direct] using word
    rw [← eq]
    simp only [Op.effect,extend,direct,↓reduceIte]
    refine ⟨by split <;> omega,.inl ⟨True.intro,True.intro,?_⟩⟩
    simp [outstanding,old,Nat.ne_of_gt (show 0 < tag a.symbol by have := tag_pos a.symbol;omega)]
  · have choices : a.symbol = 16 ∨ a.symbol = 17 := by have := ok.1;omega
    have update := replaces r a.symbol a.extra (by omega)
    have sym : a.symbol = tag w ∧ (w = 0 ∨ w = r.nonzero) := by
      simp only [Op.effect,extend,direct,↓reduceIte] at word
      split at word
      · simp [tag,show w ≠ 0 by omega];omega
      · simp [tag,show w = 0 by omega];omega
    have extra : a.extra < radix (tag w) := by
      rw [← (radix_ok w).2,← sym.1];exact ok.2
    have head : (a.effect r).next.nonzero = r.nonzero := update.2.2
    have next : (a.effect r).next.tag = tag w := by simp [Op.effect,extend,sym.1,
      Nat.not_lt_of_ge (tag_pos w)]
    have enter : outstanding r w = old r a.symbol := by rw [outstanding,ite_eq_left sym.2,sym.1]
    have leave : outstanding (a.effect r).next w = (a.effect r).next.amount := by
      rw [outstanding,head,ite_eq_left sym.2,old,next,ite_eq_left rfl]
    rw [head]
    refine ⟨remember,.inr ⟨sym.1,ite_eq_left sym.2,extra,?_,?_⟩⟩
    · rw [leave,enter];exact update.2.1
    · rw [leave,enter,← sym.1];exact update.2.1.trans update.1

theorem tally {xs : List Nat} (run : Expands r ops xs t)
    (same : xs = List.replicate n w) (memory : 0 < r.nonzero)
    (prior : Previous (radix (tag w)) (outstanding r w) i) :
    ∃ l k, Counts w ops l k ∧ Mix (radix (tag w)) (outstanding r w+n) l (i+k) ∧
      (0 < n → minimum r.nonzero w ≤ l) := by
  induction run generalizing n i with
  | nil =>
    have nil := congrArg List.length same
    rw [List.length_replicate,List.length_nil] at nil
    subst n
    exact ⟨0,0,.nil,prior.add .empty,by omega⟩
  | @cons r t a ops xs valid _ run ih =>
    have pos : 0 < (a.effect r).count := positive ..
    have h : (a.effect r).width ∈ List.replicate n w := by
      rw [← same]
      exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
    have word := List.eq_of_mem_replicate h
    have count := congrArg List.length same
    rw [List.length_append,List.length_replicate,List.length_replicate] at count
    have remain : xs = List.replicate xs.length w := by
      rw [word,← count,← List.replicate_append_replicate] at same
      exact List.append_cancel_left same
    obtain ⟨next,form⟩ := classify valid memory word
    rcases form with ⟨literal,one,zero⟩|⟨repeatTag,low,extra,join,eq⟩
    · obtain ⟨l,k,ops,charge,_⟩ := ih remain next (i := 0) (by rw [zero];exact .empty)
      rw [zero,Nat.zero_add,Nat.zero_add] at charge
      have made := prior.add (Mix.literal charge)
      rw [show xs.length+1=n by omega] at made
      exact ⟨_,_,.direct literal ops,made,by unfold minimum;split <;> omega⟩
    · have after : Previous (radix (tag w)) (outstanding (a.effect r).next w) (i+1) := by
        rw [eq];exact prior.push extra
      obtain ⟨l,k,ops,charge,_⟩ := ih remain next after
      rw [join,Nat.add_assoc,count,show i+1+k = i+(k+1) by omega] at charge
      exact ⟨_,_,.chain repeatTag ops,charge,by omega⟩

theorem summarize (ok : Expands r ops (List.replicate n w) t) (pos : 0 < n)
    (remember : 0 < r.nonzero) (available : fresh r w) :
    ∃ l k, Counts w ops l k ∧ Mix (radix (tag w)) n l k ∧ minimum r.nonzero w ≤ l := by
  have prior := fresh_start available
  obtain ⟨l,k,events,mix,low⟩ := tally ok rfl remember prior
  rw [nothing available,Nat.zero_add,Nat.zero_add] at mix
  exact ⟨l,k,events,mix,low pos⟩

end RCompress.Brotli.Run
