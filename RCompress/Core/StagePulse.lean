import RCompress.Core.StageGrammar

namespace RCompress.Wire.Script

variable {ι α : Type} {R : ι → Type}

inductive Event (R : ι → Type) (α : Type)
  | pause (script : Script R α) (suffix : Bits)
  | finish (x : α) (tail : Bits)
  | invalid

structure Stats where
  successes : Nat := 0
  misses : Nat := 0
  saved : Nat := 0
  peak : Nat := 0
  deriving Repr

def Stats.hit (a : Stats) := {a with successes := a.successes+1}
def Stats.miss (a : Stats) := {a with misses := a.misses+1}
def Stats.cut (a : Stats) (w : Nat) :=
  {a.miss with saved := a.saved+w,peak := max a.peak w}

structure Trial (R : ι → Type) (α : Type) where
  event : Event R α
  stats : Stats

def scan (n : Nat) (script : Script R α) (bs : Bits) (a : Stats) : Trial R α :=
  match script with
  | .bad => ⟨.invalid,a⟩
  | .done x => ⟨.finish x bs,a⟩
  | .need g next =>
    match g.run bs with
    | none =>
      let w := bs.length
      if w < n then ⟨.pause (.need g next) bs,a.cut w⟩ else ⟨.invalid,a.miss⟩
    | some (x,r) => scan n (next x) r a.hit

def Trial.add (n : Nat) (t : Trial R α) (bs : Bits) :=
  match t.event with
  | .invalid => t
  | .finish x r => ⟨.finish x (r++bs),t.stats⟩
  | .pause p prev => scan n p (prev++bs) t.stats

def Trial.result (t : Trial R α) : Option (α × Bits) :=
  match t.event with
  | .finish x r => some (x,r)
  | _ => none

def drive (n : Nat) (s : Script R α) (parts : List Bits) :=
  match parts with
  | [] => scan n s [] {}
  | x::xs => xs.foldl (Trial.add n) (scan n s x {})

structure Counts (n k p : Nat) (a : Stats) : Prop where
  success : a.successes ≤ k
  failure : a.misses ≤ p
  retained : a.saved ≤ (n-1)*a.misses
  maximum : a.peak ≤ n-1

def Tracks (n k : Nat) (f : Reader α) (t : Trial R α) : Prop :=
  match t.event with
  | .invalid => ∀ more, f more = none
  | .finish x r => ∀ more, f more = some (x,r++more)
  | .pause s bs => Safe n (k-t.stats.successes) s ∧ bs.length < n ∧
      (∀ more, f more = s.sequence.run (bs++more))

variable {a : Stats} {n k p : Nat} {s : Script R α}

theorem Counts.more (ok : Counts n k p a) : Counts n k (p+1) a :=
  {ok with failure := Nat.le_succ_of_le ok.failure}

theorem Counts.hit (ok : Counts n k p a) (pos : 0 < k-a.successes) :
    Counts n k p a.hit := {ok with success := by change a.successes+1 ≤ k;omega}

theorem Counts.miss (ok : Counts n k p a) : Counts n k (p+1) a.miss := by
  refine ⟨ok.success,Nat.succ_le_succ ok.failure,?_,ok.maximum⟩
  exact Nat.le_trans ok.retained (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem Counts.cut {w : Nat} (ok : Counts n k p a) (cap : w < n) :
    Counts n k (p+1) (a.cut w) := by
  refine ⟨ok.success,Nat.succ_le_succ ok.failure,?_,Nat.max_le.mpr ⟨ok.maximum,by omega⟩⟩
  change a.saved+w ≤ (n-1)*(a.misses+1)
  rw [Nat.mul_succ];exact Nat.add_le_add ok.retained (by omega)

theorem correct (safe : Safe n (k-a.successes) s) (ok : Counts n k p a) (bs : Bits) :
    Counts n k (p+1) (scan n s bs a).stats ∧
    Tracks n k (fun more => s.sequence.run (bs++more)) (scan n s bs a) ∧
    (scan n s bs a).result = s.sequence.run bs := by
  induction s generalizing bs a with
  | done x => exact ⟨ok.more,fun _ => rfl,rfl⟩
  | bad => exact ⟨ok.more,fun _ => rfl,rfl⟩
  | need g next ih =>
    rw [scan]
    cases read : g.run bs with
    | none =>
      have dead : (need g next).sequence.run bs = none := by simp [sequence,read]
      dsimp only;split
      next short => exact ⟨ok.cut short,⟨safe,short,fun _ => rfl⟩,dead.symm⟩
      next long =>
        refine ⟨ok.miss,?_,dead.symm⟩
        intro more
        simp [sequence,Grammar.permanent safe.2.1 read (Nat.le_of_not_gt long) more]
    | some pair =>
      obtain ⟨x,r⟩ := pair
      obtain ⟨w,accepted,rfl⟩ := (Grammar.run_iff ..).mp read
      have child : Safe n (k-a.hit.successes) (next x) := by
        rw [Stats.hit];dsimp;rw [← Nat.sub_sub];exact safe.2.2 x w accepted
      have eq : (fun more => (need g next).sequence.run (w++r++more)) =
          (fun more => (next x).sequence.run (r++more)) := by
        funext more;rw [List.append_assoc,sequence,Grammar.run_bind,Grammar.run_append _ accepted];rfl
      rw [eq,sequence,Grammar.run_bind,read]
      exact ih x child (ok.hit safe.1) r

end RCompress.Wire.Script
