import RCompress.Core.ReadLimit

/-! A finite script of atomic grammar reads. Indexing result types by a
    fixed type keeps scripts in Type, including IO clients' continuations. -/
namespace RCompress.Wire

inductive Script {ι : Type} (R : ι → Type) (α : Type)
  | done (value : α)
  | bad
  | need {i : ι} (atom : Grammar (R i)) (next : R i → Script R α)

namespace Script

variable {ι α β : Type} {R : ι → Type} {i : ι} {n k m : Nat}

def read (g : Grammar (R i)) : Script R (R i) := .need g .done

def chain (s : Script R α) (f : α → Script R β) : Script R β :=
  match s with
  | .done x => f x
  | .bad => .bad
  | .need g k => .need g fun x => chain (k x) f

instance : Monad (Script R) where
  pure := done
  bind := chain

def sequence : Script R α → Grammar α
  | .done x => pure x
  | .bad => Grammar.reject
  | .need g next => g >>= fun x => sequence (next x)

def Safe (n : Nat) (k : Nat) : Script R α → Prop
  | .done _ | .bad => True
  | .need g next => 0 < k ∧ g.Bounded n ∧ ∀ x a, g.accepts x a → Safe n (k-1) (next x)

theorem Safe.weaken {s : Script R α} (ok : Safe n k s) (le : k ≤ m) : Safe n m s := by
  induction s generalizing k m with
  | done | bad => trivial
  | need g next ih =>
    exact ⟨Nat.lt_of_lt_of_le ok.1 le,ok.2.1,
      fun x a h => ih x (ok.2.2 x a h) (Nat.sub_le_sub_right le _)⟩

theorem bind_run (s : Script R α) (f : α → Script R β) (bs : Bits) :
    (s >>= f).sequence.run bs = (s.sequence.run bs).bind (fun (x,r) => (f x).sequence.run r) := by
  change (chain s f).sequence.run bs = _
  induction s generalizing bs with
  | done => rfl
  | bad => rfl
  | need g k ih =>
    simp only [chain,sequence,Grammar.run_bind,Option.bind_assoc]
    cases g.run bs with
    | none => rfl
    | some pair => obtain ⟨x,r⟩ := pair;exact ih x r

theorem Safe.bind {s : Script R α} {f : α → Script R β} (ok : Safe n k s)
    (tail : ∀ x a, s.sequence.accepts x a → Safe n m (f x)) : Safe n (m+k) (s >>= f) := by
  change Safe n (m+k) (chain s f)
  induction s generalizing k with
  | done x => exact (tail x [] ⟨rfl,rfl⟩).weaken (by omega)
  | bad => trivial
  | need g next ih =>
    have pos := ok.1
    refine ⟨by omega,ok.2.1,fun x a got => ?_⟩
    rw [show m+k-1 = m+(k-1) by omega]
    apply ih x (ok.2.2 x a got)
    exact fun y b matchY => tail y (a++b) ⟨x,a,b,got,matchY,rfl⟩

structure Models (n k : Nat) (s : Script R α) (g : Grammar α) : Prop where
  safe : Safe n k s
  exact : ∀ bs, s.sequence.run bs = g.run bs

variable {s : Script R α} {g : Grammar α}

theorem Models.lookup (ok : Models n k s g) (x : α) (a : Bits)
    (hit : s.sequence.accepts x a) : g.accepts x a := by
  have read := s.sequence.run_append hit []
  rw [ok.exact] at read
  obtain ⟨_,accepted,eq⟩ := (Grammar.run_iff ..).mp read
  simp only [List.append_nil] at eq
  exact eq.symm ▸ accepted

theorem Models.bind {f : α → Script R β} {h : α → Grammar β}
    (ok : Models n k s g) (tail : ∀ x a, g.accepts x a → Models n m (f x) (h x)) :
    Models n (m+k) (s >>= f) (g >>= h) := by
  refine ⟨ok.safe.bind fun x a got => (tail x a (ok.lookup x a got)).safe,fun bs => ?_⟩
  rw [bind_run,ok.exact,Grammar.run_bind]
  cases hit : g.run bs with
  | none => rfl
  | some pair =>
    obtain ⟨x,r⟩ := pair
    obtain ⟨a,valid,_⟩ := (Grammar.run_iff ..).mp hit
    exact (tail x a valid).exact r

theorem Models.weaken (ok : Models n k s g) (le : k ≤ m) : Models n m s g :=
  ⟨ok.safe.weaken le,ok.exact⟩

theorem pure_ok (x : α) : Models n k (R := R) (pure x) (pure x) := ⟨trivial,fun _ => rfl⟩
theorem bad_ok : Models n k (R := R) (.bad : Script R α) Grammar.reject := ⟨trivial,fun _ => rfl⟩

theorem read_ok {g : Grammar (R i)} (bound : g.Bounded n) :
    Models n 1 (read g) g := by
  refine ⟨⟨Nat.zero_lt_succ _,bound,fun _ _ _ => trivial⟩,fun bs => ?_⟩
  simp only [read,sequence,Grammar.run_bind,Grammar.run_pure]
  cases g.run bs with
  | some p => cases p;rfl
  | none => rfl

end Script
end RCompress.Wire
