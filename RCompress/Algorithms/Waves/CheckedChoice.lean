import RCompress.Algorithms.Waves.VerifiedChoice

namespace RCompress.LZ.Wave.Rebase.Policy

/-- A source check failure and a resource-policy failure are distinct. -/
inductive Answer where
  | refused
  | infeasible
  | chosen (plan : Choice)
  deriving Repr, DecidableEq

def plan (p : Limits) (old credit : Nat) (ts : List Token) (menu : List Mode) (f : Fee)
    (budget allowed : Nat) : Answer :=
  if check p old credit ts then
    match choose ts menu f budget (min p.window allowed) with
    | none => .infeasible
    | some q => .chosen q
  else .refused

def read (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) (menu : List Mode)
    (f : Fee) (budget allowed : Nat) : Option Bytes :=
  match plan p h.length credit ts menu f budget allowed with
  | .chosen q => q.run menu h ts
  | _ => none

variable {ts : List Token} {menu : List Mode} {allowed budget credit : Nat} {f : Fee}
    {p : Limits} {h out : Bytes} {z : Choice}

def LegalSource (p : Limits) (h : Bytes) (credit : Nat) (ts : List Token) :=
  ∃ out, Expands p h ts out ∧ out.length ≤ credit

theorem refused : plan p h.length credit ts menu f budget allowed = .refused ↔
    ¬ LegalSource p h credit ts := by
  rw [plan,LegalSource,← preflight]
  split
  · cases choose ts menu f budget (min p.window allowed) <;> simp_all
  next no => exact iff_of_true rfl no

theorem infeasible : plan p h.length credit ts menu f budget allowed = .infeasible ↔
    LegalSource p h credit ts ∧ ¬ Within ts menu f budget (min p.window allowed) := by
  rw [plan,LegalSource,← preflight]
  split
  next yes =>
    have ⟨_,valid,_⟩ := complete yes
    rw [← impossible valid]
    cases choose ts menu f budget (min p.window allowed) <;> simp [yes]
  next no => simp [no]

theorem selected (hit : plan p h.length credit ts menu f budget allowed = .chosen z) :
    LegalSource p h credit ts ∧ Certified ts menu f budget (min p.window allowed) z := by
  rw [plan] at hit
  split at hit
  next yes =>
    obtain ⟨v,valid,fit⟩ := complete yes
    cases eq : choose ts menu f budget (min p.window allowed) with
    | none => rw [eq] at hit;contradiction
    | some q =>
      rw [eq] at hit
      cases hit
      exact ⟨⟨_,valid,fit⟩,valid_choice valid eq⟩
  next => contradiction

theorem accept : read p h credit ts menu f budget allowed = some out ↔
    Expands p h ts out ∧ out.length ≤ credit ∧
      Within ts menu f budget (min p.window allowed) := by
  rw [read]
  cases hit : plan p h.length credit ts menu f budget allowed with
  | refused =>
    constructor
    · intro h;contradiction
    · rintro ⟨live,ok,_⟩;exact (refused.mp hit ⟨out,live,ok⟩).elim
  | infeasible =>
    constructor
    · intro h;contradiction
    · rintro ⟨_,_,ok⟩;exact ((infeasible.mp hit).2 ok).elim
  | chosen q =>
    obtain ⟨⟨v,ok,fit⟩,valid⟩ := selected hit
    constructor
    · intro yes
      have eq : q.run menu h ts = some out := yes
      rw [valid.replay ok] at eq
      cases eq;exact ⟨ok,fit,valid.possible⟩
    · rintro ⟨live,_,_⟩;exact valid.replay live

end RCompress.LZ.Wave.Rebase.Policy

namespace RCompress.LZ.Wave.Rebase.Policy

variable {ts : List Token} {menu : List Mode} {m : Mode} {credit : Nat}
    {p : Limits} {h out : Bytes}

theorem expand (yes : m ∈ menu) (f : Fee) {xs : List Op} {tasks : List Task}
    (ok : Schedule [m] xs tasks) :
    Schedule menu xs tasks ∧ bill f tasks = tasks.length * f m := by
  induction ok with
  | nil => simp [Schedule.nil,bill]
  | @issue a b now tail live part _ ih =>
    obtain rfl := List.mem_singleton.mp live
    refine ⟨.issue yes part ih.1,?_⟩
    have eq := ih.2
    rw [List.length_cons,Nat.succ_mul]
    rw [bill] at eq
    rw [bill,List.map_cons,List.sum_cons,eq,Nat.add_comm]

theorem fallback (valid : Expands p h ts out) (fit : out.length ≤ credit)
    (yes : m ∈ menu) (wide : 0 < m.width) (f : Fee) :
    Within ts menu f (credit*f m) p.window := by
  have src := maximal valid (window valid)
  have live := src.read valid
  obtain ⟨tasks,schedule⟩ := DP.feasible live (List.mem_singleton.mpr rfl) wide (Nat.le_refl _)
  rw [List.take_length] at schedule
  have ⟨ok,billEq⟩ := expand yes f schedule
  have less := schedule.count.2
  rw [Wave.size live] at fit
  exact ⟨_,src,_,ok,by rw [billEq];exact Nat.mul_le_mul_right _ (Nat.le_trans less fit)⟩

theorem scalar (yes : m ∈ menu) (wide : 0 < m.width) (f : Fee) (p : Limits)
    (h : Bytes) (credit : Nat) (ts : List Token) :
    read p h credit ts menu f (credit*f m) p.window = scalarRead p h credit ts := by
  cases eq : scalarRead p h credit ts with
  | some out =>
    have ⟨valid,fit⟩ := accepted.mp eq
    exact accept.mpr ⟨valid,fit,by rw [Nat.min_self];exact fallback valid fit yes wide f⟩
  | none =>
    cases hit : read p h credit ts menu f (credit*f m) p.window with
    | none => rfl
    | some out =>
      obtain ⟨valid,fit,_⟩ := accept.mp hit
      have bad := accepted.mpr ⟨valid,fit⟩
      rw [eq] at bad;contradiction

end RCompress.LZ.Wave.Rebase.Policy
