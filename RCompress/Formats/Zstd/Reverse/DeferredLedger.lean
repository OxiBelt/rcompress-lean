import RCompress.Formats.Zstd.Reverse.DeferredOrder

namespace RCompress.Zstd.Backward.Deferred

def collect (d : Nat) : Pending → Pending × Nat
  | [] => ([],0)
  | x::xs =>
    let rest := collect d xs
    match x.update d with
    | .waiting y => (y::rest.1,rest.2)
    | .paid n => (rest.1,n+rest.2)

def attach (d : Nat) (last : Bool) (xs : Pending) :=
  let tail := collect d xs
  (Entry.start d last::tail.1,tail.2)

theorem survivors (d : Nat) (xs : Pending) :
    (collect d xs).1 = xs.filterMap (fun x => (x.update d).pending) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,List.filterMap_cons]
    cases x.update d <;> simp [Result.pending,ih]

theorem amount (d : Nat) (xs : Pending) :
    (collect d xs).2 = (xs.map fun x => (x.update d).settled).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,List.map_cons,List.sum_cons]
    cases x.update d <;> simp [Result.settled,ih]

theorem agrees {xs : Pending} (ok : ∀ x ∈ xs, x.Valid) (d : Nat) (r : Repeats) (l : Nat) :
    (collect d xs).2 + due (collect d xs).1 r l = due xs (Zstd.move r d) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ⟨first,other⟩ := List.forall_mem_cons.mp ok
    have rest := ih other
    have current := Entry.correct first d r l
    rw [collect]
    cases e : x.update d <;>
      simp only [e,Result.cost,due,List.map_cons,List.sum_cons] at current rest ⊢ <;> omega

theorem Ordered.literal {xs : Pending} (ok : Ordered xs) : Ordered (Deferred.literal xs) := by
  constructor
  · intro x hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
    rw [(Entry.parts y).2.2.2]
    exact ok.1 _ mem
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ ok.2
    intro a b h
    simp only [Earlier,(a.parts).1,(b.parts).1,(a.parts).2.1]
    exact h

theorem Ordered.attach {xs : Pending} (ok : Ordered xs) (d : Nat) (last : Bool) :
    Ordered (Deferred.attach d last xs).1 := by
  rw [Deferred.attach,survivors]
  constructor
  · refine List.forall_mem_cons.mpr ⟨Entry.fresh ..,?_⟩
    intro x hit
    obtain ⟨a,mem,kept⟩ := List.mem_filterMap.mp hit
    exact (Entry.kept (ok.1 _ mem) kept).1
  · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_filterMap.mpr ?_⟩
    · intro a hit
      obtain ⟨x,mem,kept⟩ := List.mem_filterMap.mp hit
      exact Deferred.initial (ok.1 _ mem) kept last
    · refine List.Pairwise.imp_of_mem ?_ ok.2
      intro x y a b early _ left _ right
      exact early.update (ok.1 _ a) (ok.1 _ b) left right

end RCompress.Zstd.Backward.Deferred
