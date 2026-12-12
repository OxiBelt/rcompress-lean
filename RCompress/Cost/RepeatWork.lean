import RCompress.Algorithms.RepeatFast
import RCompress.Cost.Group

namespace RCompress.Zstd.DP
open RCompress.Zstd.Seq

variable {q : Request} {row : Row} {r : Repeats} {x : Label}

/-- Positive distances always have an explicit alias. -/
theorem expansion_floor (price : Nat → Nat) (row : Row) (pos : 0 < q.distance) :
    row.labels.length ≤ (expand price row q).length := by
  cases row with
  | mk base xs =>
    simp only [expand]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := List.length_pos_of_mem (raw_alias x.state q.literals pos)
      simp only [List.length_cons,List.flatMap_cons,List.length_append,List.length_map]
      omega

theorem singleton_only (pos : 0 < q.distance) (atMost : (aliases r q.literals q.distance).length ≤ 1) :
    Forced r q := by
  apply (iff_unique pos).mpr
  have mem := raw_alias r q.literals pos
  generalize aliases r q.literals q.distance = xs at *
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have eq : xs = [] := by rw [List.length_cons] at atMost;exact List.length_eq_zero_iff.mp (by omega)
    subst xs
    rw [List.mem_singleton] at mem
    exact congrArg (fun v => [v]) mem.symm

theorem at_least_two (price : Nat → Nat) (live : row.labels ≠ []) (pos : 0 < q.distance)
    (no : shortcut row q = none) : 2 ≤ (expand price row q).length := by
  have lower := expansion_floor price row pos
  apply Classical.byContradiction
  intro tooFew
  have eq : row.labels.length = 1 := by have := List.length_pos_iff.mpr live;omega
  obtain ⟨x,one⟩ := List.length_eq_one_iff.mp eq
  have forced : Forced x.state q := by
    simp only [expand,one,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map] at tooFew
    exact singleton_only pos (by omega)
  rw [shortcut_iff.mpr ⟨one,forced⟩] at no
  contradiction

theorem stays_live (price : Nat → Nat) (ok : Coherent row) (live : row.labels ≠ [])
    (pos : 0 < q.distance) : (advance price row q).labels ≠ [] := by
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil _ live
  have tr := (alias_iff.mp (raw_alias x.state q.literals pos)).1
  obtain ⟨y,hy,_⟩ := advance_cover (price := price) (q := q) ok mem tr rfl
  exact List.ne_nil_of_mem hy

structure Events where
  labels : Nat := 0
  candidates : Nat := 0
  guards : Nat := 0
  skipped : Nat := 0
  routed : Nat := 0
  remaining : Nat := 0
  writes : Nat := 0
  deriving Repr, Inhabited, BEq

def Events.plus (a b : Events) : Events :=
  ⟨a.labels+b.labels,a.candidates+b.candidates,a.guards+b.guards,a.skipped+b.skipped,
    a.routed+b.routed,a.remaining+b.remaining,a.writes+b.writes⟩

def Events.base (u : Events) (eq : Nat) := 12*u.labels + 5*eq*u.candidates

def Events.fastBill (u : Events) :=
  u.guards + 5*u.skipped + 8*u.routed + 12*u.remaining + 6*u.writes

def events (price : Nat → Nat) (row : Row) (q : Request) :=
  let l := row.labels.length
  let m := (expand price row q).length
  let guard := if l = 1 then 6 else 1
  match shortcut row q with
  | some _ => Events.mk l m guard 1 0 0 0
  | none => Events.mk l m guard 0 1 l m

theorem saving (price : Nat → Nat) (live : row.labels ≠ []) (pos : 0 < q.distance) :
    let u := events price row q
    u.fastBill + 4 ≤ u.base 3 := by
  have lo := expansion_floor price row pos
  have positive := List.length_pos_iff.mpr live
  simp only [events]
  split
  · simp only [Events.fastBill,Events.base]
    split <;> omega
  next no =>
    have := at_least_two price live pos no
    simp only [Events.fastBill,Events.base]
    split <;> omega

def profile (row : Row) : List Request → Events
  | [] => {}
  | q :: qs =>
    let price := if qs = [] then Nat.log2 else firstPrice
    (events price row q).plus (profile (advance price row q) qs)

theorem savings (ds : List Request) (ok : Coherent row) (live : row.labels ≠ [])
    (pos : ∀ v ∈ ds, 0 < v.distance) :
    let u := profile row ds
    u.fastBill + 4*ds.length ≤ u.base 3 := by
  induction ds generalizing row with
  | nil => simp [profile,Events.base,Events.fastBill]
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp pos
    let price := if qs = [] then Nat.log2 else firstPrice
    have top := saving price live head
    have rest := ih (advance_coherent ..) (stays_live price ok live head) tail
    simp only [profile,Events.base,Events.fastBill,Events.plus,List.length_cons] at top rest ⊢
    unfold price at top rest
    omega

theorem measurements (ds : List Request) (ok : Coherent row) (prior : Nat) :
    let u := profile row ds
    u.skipped + u.routed = ds.length ∧ u.labels ≤ 5*ds.length ∧
    u.candidates ≤ 20*ds.length ∧ u.remaining + u.skipped = u.labels ∧
    u.writes + u.skipped = u.candidates ∧
    (Group.audit row prior ds).2 = prior + 4*u.labels := by
  induction ds generalizing row prior with
  | nil => simp [profile,Group.audit]
  | cons q qs ih =>
    let price := if qs = [] then Nat.log2 else firstPrice
    have tail := ih (row := advance price row q) (advance_coherent ..) (prior+4*row.labels.length)
    have le := ok.1
    have count := expand_bound ok q price
    simp only [profile,Group.audit,List.length_cons,events,Events.plus]
    unfold price at tail count
    split
    next x got =>
      obtain ⟨single,only⟩ := shortcut_iff.mp got
      simp only [single,expand,unique only,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.length_map,List.length_singleton] at tail ⊢
      omega
    next => simp only;omega

def scan (row : Row) (spent : Events) : List Request → Events
  | [] => spent
  | q :: qs =>
    let price := if qs = [] then Nat.log2 else firstPrice
    scan (step price row q) (spent.plus (events price row q)) qs

theorem scan_eq (qs : List Request) (ok : Coherent row) (prior : Events) :
    scan row prior qs = prior.plus (profile row qs) := by
  induction qs generalizing row prior with
  | nil => rfl
  | cons q qs ih =>
    rw [scan,step_eq _ ok,ih (advance_coherent ..),profile]
    simp [Events.plus,Nat.add_assoc]

theorem requested {c : Context} {t : Repeats} {h a xs : Bytes} {qs : List Sequence}
    {ds : List Request} (run : Executes c r h a qs xs t) (trace : requests r qs = some (ds,t)) :
    ∀ v ∈ ds, 0 < v.distance := by
  induction run generalizing ds with
  | last =>
    simp [requests] at trace
    simp [trace]
  | next _ _ tr _ _ copy tail ih =>
    obtain ⟨ds',got,_⟩ := tail.erase
    simp [requests,resolve_iff.mpr tr,got] at trace
    subst ds
    exact List.forall_mem_cons.mpr ⟨copy.1,ih got⟩

theorem from_execution {c : Context} {t : Repeats} {h a xs : Bytes} {qs : List Sequence}
    {ds : List Request} (run : Executes c r h a qs xs t) (trace : requests r qs = some (ds,t)) :
    let u := scan (start r) {} ds
    u.fastBill + 4*qs.length ≤ u.base 3 ∧ 4*u.labels = Group.checks r qs := by
  have pos := requested run trace
  have save := savings ds (start_coherent r) (by simp [start]) pos
  have m := (measurements ds (start_coherent r) 0).2.2.2.2.2
  obtain ⟨_,other,valid⟩ := run.erase
  rw [trace] at other
  cases other
  have len : qs.length = ds.length := by simpa using valid.length
  rw [scan_eq _ (start_coherent r)]
  simp [Events.plus,Group.checks,trace,len,m]
  exact save

theorem reversal :
    let u := events Nat.log2 (start initial) ⟨1,1⟩
    u.base 1 = 22 ∧ u.fastBill = 38 ∧ u.base 3 = 42 := by decide +kernel

theorem forced_gain :
    let u := events Nat.log2 (start initial) ⟨0,1⟩
    u.base 1 = 17 ∧ u.fastBill = 11 ∧ u.base 3 = 27 := by decide +kernel

end RCompress.Zstd.DP
