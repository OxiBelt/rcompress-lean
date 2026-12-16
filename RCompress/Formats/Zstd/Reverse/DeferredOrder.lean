import RCompress.Formats.Zstd.Reverse.DeferredLiteral
import RCompress.Formats.Zstd.Reverse.DeferredRelease

namespace RCompress.Zstd.Backward.Deferred

def Earlier (x y : Entry) :=
  y.prior.has x.target ∧ ∀ d, x.prior.has d → y.prior.has d

def Ordered (xs : Pending) := (∀ x ∈ xs, x.Valid) ∧ xs.Pairwise Earlier

variable {x y a b : Entry} {d : Nat} {xs : Pending}

theorem Earlier.level (good : x.Valid) (h : Earlier x y) : x.prior.level < y.prior.level := by
  obtain ⟨p,u,pos,last⟩ := x
  obtain ⟨q,v,lit,stop⟩ := y
  cases p
  case' one a => have left := h.2 a rfl
  case' two a b =>
    have left := h.2 a (.inl rfl)
    have right := h.2 b (.inr rfl)
  all_goals cases q <;> simp only [Entry.Valid,Prior.valid,Prior.has,Earlier,Prior.level] at * <;> grind

theorem Earlier.different (later : y.Valid) (h : Earlier x y) : x.target ≠ y.target := by
  intro eq
  exact later.2 (eq ▸ h.1)

theorem Earlier.update (prior : Earlier x y) (first : x.Valid) (second : y.Valid)
    (left : (x.update d).pending = some a) (right : (y.update d).pending = some b) :
    Earlier a b := by
  obtain ⟨_,target,_,_,xs⟩ := Entry.kept first left
  obtain ⟨_,_,_,_,ys⟩ := Entry.kept second right
  refine ⟨(ys _).mpr (.inr (target.symm ▸ prior.1)),?_⟩
  intro e seen
  exact (ys e).mpr ((xs e).mp seen |>.imp_right (prior.2 e))

theorem initial (ok : x.Valid) (survives : (x.update d).pending = some y) (last : Bool) :
    Earlier (Entry.start d last) y := by
  have seen := (Entry.kept ok survives).2.2.2.2
  exact ⟨(seen d).mpr (.inl rfl),fun _ hit => by contradiction⟩

theorem Ordered.room (ok : Ordered xs) {n : Nat} (le : n ≤ 3)
    (all : ∀ x ∈ xs, n ≤ x.prior.level) : xs.length+n ≤ 3 := by
  induction xs generalizing n with
  | nil => simpa using le
  | cons x xs ih =>
    have ⟨valid,rest⟩ := List.forall_mem_cons.mp ok.1
    have ⟨early,more⟩ := List.pairwise_cons.mp ok.2
    have low := all x List.mem_cons_self
    have limit : x.prior.level < 3 := by cases x.prior <;> simp [Prior.level]
    have next := ih ⟨rest,more⟩ (n := x.prior.level+1) limit
      (fun _ hit => (early _ hit).level valid)
    rw [List.length_cons];omega

theorem Ordered.bound (ok : Ordered xs) : xs.length ≤ 3 :=
  ok.room (Nat.zero_le _) (fun _ _ => Nat.zero_le _)

theorem Ordered.distinct (ok : Ordered xs) : (xs.map Entry.target).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have rest := (List.forall_mem_cons.mp ok.1).2
    obtain ⟨prior,tail⟩ := List.pairwise_cons.mp ok.2
    refine List.pairwise_cons.mpr ⟨?_,ih ⟨rest,tail⟩⟩
    intro d hit
    obtain ⟨y,here,rfl⟩ := List.mem_map.mp hit
    exact (prior y here).different (rest _ here)

end RCompress.Zstd.Backward.Deferred
