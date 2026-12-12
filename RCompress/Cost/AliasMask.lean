import RCompress.Cost.RepeatWork
import RCompress.Algorithms.AliasMask

namespace RCompress.Zstd.DP
open RCompress.Zstd.Seq

/-- Charge five predicates to each three-test mask, including the
    validity and literal-count guards. -/
def Events.maskedFilter (u : Events) (eq : Nat) := 5*u.labels + 5*eq*u.candidates
def Events.maskedSlots (u : Events) :=
  u.guards + 5*u.skipped + 8*u.routed + 5*u.remaining + 6*u.writes

theorem mask_gain (u : Events) (eq : Nat) :
    u.maskedFilter eq + 7*u.labels = u.base eq ∧
    u.maskedSlots + 7*u.remaining = u.fastBill := by
  simp only [Events.maskedFilter,Events.maskedSlots,Events.base,Events.fastBill]
  omega

variable {row : Row} {q : Request}

theorem agreement (price : Nat → Nat) (live : row.labels ≠ []) (pos : 0 < q.distance) :
    let u := events price row q
    u.maskedFilter 1 + 1 ≤ u.maskedSlots ∧ u.maskedSlots + 4 ≤ u.maskedFilter 3 := by
  have lo := expansion_floor price row pos
  have positive := List.length_pos_iff.mpr live
  simp only [events]
  split
  next x got =>
    obtain ⟨single,only⟩ := shortcut_iff.mp got
    simp [Events.maskedFilter,Events.maskedSlots,single,expand,unique only]
  next no =>
    have := at_least_two price live pos no
    simp only [Events.maskedFilter,Events.maskedSlots]
    split <;> omega

theorem schedules (ds : List Request) (ok : Coherent row) (live : row.labels ≠ [])
    (pos : ∀ v ∈ ds, 0 < v.distance) :
    let u := profile row ds
    u.maskedFilter 1 + ds.length ≤ u.maskedSlots ∧
    u.maskedSlots + 4*ds.length ≤ u.maskedFilter 3 := by
  induction ds generalizing row with
  | nil => simp [profile,Events.maskedFilter,Events.maskedSlots]
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp pos
    let price := if qs = [] then Nat.log2 else firstPrice
    have top := agreement price live head
    have rest := ih (advance_coherent ..) (stays_live price ok live head) tail
    simp only [profile,Events.maskedFilter,Events.maskedSlots,Events.plus,List.length_cons] at top rest ⊢
    unfold price at top rest
    omega

/-- At an intermediate price either schedule may win. -/
theorem two_cases :
    let a := events Nat.log2 (start initial) ⟨1,1⟩
    let b := events Nat.log2 (start initial) ⟨0,1⟩
    a.maskedFilter 2 < a.maskedSlots ∧ b.maskedSlots < b.maskedFilter 2 := by decide +kernel

theorem crossover (u : Events) (balance : u.remaining + u.skipped = u.labels)
    (candidates : u.writes + u.skipped = u.candidates) :
    u.maskedSlots < u.maskedFilter 2 ↔
      u.guards + 8*u.routed < 4*u.writes + 10*u.skipped := by
  unfold Events.maskedSlots Events.maskedFilter
  omega

theorem executed {c : Context} {r t : Repeats} {h a xs : Bytes} {qs : List Sequence}
    {ds : List Request} (run : Executes c r h a qs xs t) (trace : requests r qs = some (ds,t)) :
    let u := scan (start r) {} ds
    u.maskedFilter 1 + qs.length ≤ u.maskedSlots ∧
    u.maskedSlots + 4*qs.length ≤ u.maskedFilter 3 ∧
    (u.maskedSlots < u.maskedFilter 2 ↔
      u.guards + 8*u.routed < 4*u.writes + 10*u.skipped) := by
  have pos := requested run trace
  have save := schedules ds (start_coherent r) (by simp [start]) pos
  obtain ⟨_,_,_,bal,eq,_⟩ := measurements ds (start_coherent r) 0
  obtain ⟨_,other,valid⟩ := run.erase
  rw [trace] at other
  cases other
  have len : qs.length = ds.length := by simpa using valid.length
  rw [scan_eq _ (start_coherent r),len]
  have zero (x : Events) : Events.plus {} x = x := by simp [Events.plus]
  rw [zero]
  exact ⟨save.1,save.2,crossover _ bal eq⟩

end RCompress.Zstd.DP
