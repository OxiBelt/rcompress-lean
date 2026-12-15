import RCompress.Algorithms.Waves.HistoryFrontier
import RCompress.Algorithms.Waves.RebaseOracle

namespace RCompress.LZ.Wave.Rebase.History
open Bounds

variable {α : Type} [DecidableEq α] (g : Metric α)

def stamp (c : Nat) (x : Label α) : Label (Nat × α) := ⟨(c,x.price),x.rev⟩

/-- Stream the new labels in order of increasing history.
    Each iteration keeps the old row for just one comparison. -/
def sweep (ts : List Token) (menu : List Mode) (w hi start : Nat) (old : List (Label α)) :
    List (Label (Nat × α)) :=
  if start ≤ hi then
    let now := rows g ts menu start
    let next := max (start+1) (band w start (hi+1) ts).2
    (novel old now).map (stamp start) ++ sweep ts menu w hi next now
  else []
termination_by hi+1-start
decreasing_by omega

def frontier (ts : List Token) (menu : List Mode) (hi : Nat) :=
  sweep g ts menu (Local.widest menu) hi (required ts) []

variable {p : Limits} {h out : Bytes} {ts : List Token} {menu : List Mode}
    {w hi c : Nat} {x : α}

theorem batch {old start} (valid : Expands p h ts out) (room : required ts ≤ start)
    (le : start ≤ hi) (was : Prior g ts menu start old) :
    (c,x) ∈ ((novel old (rows g ts menu start)).map (stamp start)).map Label.price ↔
      c = start ∧ Efficient g ts menu hi c x := by
  rw [List.map_map,List.mem_map]
  constructor
  · rintro ⟨z,hit,eq⟩
    cases eq
    exact ⟨rfl,(filter g valid room le was).mp (List.mem_map.mpr ⟨z,hit,rfl⟩)⟩
  · rintro ⟨rfl,ok⟩
    obtain ⟨z,hit,rfl⟩ := List.mem_map.mp ((filter g valid room le was).mpr ok)
    exact ⟨_,hit,rfl⟩

theorem tail {start old} (valid : Expands p h ts out) (room : required ts ≤ start)
    (width : ∀ m ∈ menu, m.width ≤ w) (was : Prior g ts menu start old) :
    (c,x) ∈ (sweep g ts menu w hi start old).map Label.price ↔
      start ≤ c ∧ Efficient g ts menu hi c x := by
  rw [sweep]
  split
  next le =>
    have lt := Nat.lt_succ_of_le le
    have ⟨_,_,later,_⟩ := safe (w := w) valid room lt
    dsimp only
    rw [List.map_append,List.mem_append,batch g valid room le was,Nat.max_eq_right later,
      tail valid (Nat.le_trans room (Nat.le_of_lt later)) width (prior g valid room lt width)]
    constructor
    · rintro (⟨rfl,ok⟩|⟨l,ok⟩)
      · exact ⟨Nat.le_refl _,ok⟩
      · exact ⟨by omega,ok⟩
    · rintro ⟨before,ok⟩
      by_cases first : c = start
      · exact .inl ⟨first,ok⟩
      · right
        exact ⟨Nat.le_of_not_gt fun u => skipped g valid room lt (by omega) u width ok,ok⟩
  next =>
    constructor
    · intro no;contradiction
    · rintro ⟨_,l,_⟩;omega
termination_by hi+1-start
decreasing_by omega

theorem exact (valid : Expands p h ts out) :
    (c,x) ∈ (frontier g ts menu hi).map Label.price ↔ Efficient g ts menu hi c x := by
  have width : ∀ m ∈ menu, m.width ≤ Local.widest menu := fun m yes => (Local.contains menu m yes).1
  rw [frontier,tail g valid (Nat.le_refl _) width (start g ts menu)]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,⟨_,ok,_⟩,_⟩
  exact ok.required_le

end RCompress.LZ.Wave.Rebase.History

namespace RCompress.LZ.Wave.Rebase.History
open Bounds

variable {α : Type} [DecidableEq α] (g : Metric α)
    {p : Limits} {h out : Bytes} {ts : List Token} {menu : List Mode}
    {w hi : Nat} {x : Label (Nat × α)}

theorem emitted {start old} (hit : x ∈ sweep g ts menu w hi start old) :
    ∃ c ∈ Bounds.walk w (hi+1) ts start, ∃ y ∈ rows g ts menu c, x = stamp c y := by
  rw [sweep] at hit
  split at hit
  next le =>
    rw [Bounds.walk,ite_eq_left (Nat.lt_succ_of_le le)]
    rcases List.mem_append.mp hit with now|later
    · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp now
      exact ⟨_,List.mem_cons_self,_,(List.mem_filter.mp mem).1,rfl⟩
    · obtain ⟨c,seen,one,mem,eq⟩ := emitted later
      exact ⟨_,List.mem_cons_of_mem _ seen,one,mem,eq⟩
  next => contradiction
termination_by hi+1-start
decreasing_by omega

def replay (ts : List Token) (menu : List Mode) (h : Bytes) (label : Label (Nat × α)) :=
  perform menu h (Shortcut.program label.price.1 ts) label.tasks

theorem correct (valid : Expands p h ts out) (hit : x ∈ frontier g ts menu hi) :
    x.price.1 ≤ hi ∧ demand (Shortcut.program x.price.1 ts) = x.price.1 ∧
    g.score x.tasks = x.price.2 ∧ replay ts menu h x = some out := by
  obtain ⟨c,seen,y,mem,rfl⟩ := emitted g hit
  have live := Shortcut.accurate c valid
  rw [rows,Local.frontier,Local.recovered g live] at mem
  have ⟨ok,eq⟩ := g.valid mem
  exact ⟨((keys_iff valid).mp seen).2.1,demand_key valid seen,eq.symm,ok.execute live⟩

end RCompress.LZ.Wave.Rebase.History
