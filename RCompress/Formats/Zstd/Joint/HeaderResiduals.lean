import RCompress.Formats.Zstd.Joint.HeaderMargins

namespace RCompress.Zstd.Joined.Stored.Meter

def Same (c : Meter) (x y h : Nat) :=
  ∀ p ≤ h, c.change x y p = c.change x y 0

variable (c : Meter) {x y h p j : Nat}

theorem zero_sum : c.Same x y h ↔
    (c.margin x y h).value + (c.margin y x h).value = 0 := by
  obtain ⟨i,a,up⟩ := c.highest x y h
  obtain ⟨k,b,down⟩ := c.highest y x h
  constructor
  · intro all
    rw [a,b,all _ i]
    have eq := all _ k
    unfold change at *
    omega
  · intro total q le
    have u₀ := up 0 (Nat.zero_le _)
    have d₀ := down 0 (Nat.zero_le _)
    have u := up q le
    have d := down q le
    unfold change at *
    omega

theorem shift (ok : c.Same x y h) (room : j+p ≤ h) :
    c.Same (x+j) (y+j) p := by
  intro q le
  have a := ok (j+q) (by omega)
  have b := ok j (by omega)
  simp only [change,Nat.add_zero,Nat.add_assoc] at a b ⊢
  exact a.trans b.symm

theorem quiet (same : c.pay (x+h) = c.pay x) (le : p ≤ h) : c.pay (x+p) = c.pay x := by
  have := c.ordered (show x ≤ x+p by omega)
  have := c.ordered (show x+p ≤ x+h by omega)
  omega

theorem silent (a : c.pay (x+h) = c.pay x) (b : c.pay (y+h) = c.pay y) : c.Same x y h := by
  intro q le
  rw [change,change,c.quiet a le,c.quiet b le,Nat.add_zero,Nat.add_zero]

/-- Each live count lies within h positions before at least one event. -/
def seeds (stop h : Nat) :=
  stop :: (c.rises.flatMap fun r => (List.range h).map fun d => r.1-(d+1))

theorem amount (stop h : Nat) : (c.seeds stop h).length = c.rises.length*h+1 := by
  rw [seeds,List.length_cons]
  generalize c.rises = xs
  induction xs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      List.length_cons,Nat.succ_mul]
    omega

theorem cover (stop : Nat) (rest : c.pay (stop+h) = c.pay stop) (x : Nat) :
    ∃ y ∈ c.seeds stop h, c.Same x y h := by
  by_cases frozen : c.pay (x+h) = c.pay x
  · exact ⟨stop,List.mem_cons_self,c.silent frozen rest⟩
  obtain ⟨q,hit,_,eq⟩ := c.reaches (n := x) (Nat.le_refl h)
  rcases List.mem_cons.mp hit with hq|seen
  · rw [hq,Nat.add_zero] at eq
    exact (frozen eq.symm).elim
  obtain ⟨live,pre⟩ := List.mem_filter.mp seen
  obtain ⟨r,mem,dist⟩ := List.mem_map.mp live
  have ⟨positive,small⟩ := of_decide_eq_true pre
  refine ⟨x,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,mem,?_⟩),fun _ _ => by simp [change]⟩
  exact List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega),by omega⟩

end RCompress.Zstd.Joined.Stored.Meter

namespace RCompress.Zstd.Joined.Stored
theorem lit_cover (u : Bool) (h x : Nat) :
    ∃ y ∈ (litMeter u).seeds 4096 h, (litMeter u).Same x y h := by
  refine (litMeter u).cover _ ?_ x
  rw [lit_value,lit_value]
  exact congrArg (8*·) ((literalStair u).steady (4096+h) (Nat.le_add_right ..))

theorem seq_cover (h x : Nat) :
    ∃ y ∈ seqMeter.seeds 32512 h, seqMeter.Same x y h := by
  refine seqMeter.cover _ ?_ x
  rw [seq_value,seq_value]
  exact sequenceStair.steady (32512+h) (Nat.le_add_right ..)

end RCompress.Zstd.Joined.Stored
