import RCompress.Formats.Zstd.Reverse.CompleteDomains

namespace RCompress.Zstd.Backward

theorem emitted (xs : List Tagged) : Generated (compile xs) := by
  cases xs with
  | nil =>
    intro q k h
    cases h
    trivial
  | cons x xs => exact generated _ _ _

theorem stays {p : Nat → Prop} {xs : List Tagged} (all : Construct.allowed p xs) :
    Stored p (compile xs) := by
  induction xs with
  | nil => exact opened _
  | cons x xs ih =>
    exact preserves (ih (fun y h => all y (List.mem_cons_of_mem _ h))) (all x List.mem_cons_self) _

def alphabet (xs : List Tagged) : List Nat := xs.filterMap fun (t,_) =>
  match t with | .lit _ => none | .copy d _ => some d

theorem self (xs : List Tagged) : Construct.allowed (· ∈ alphabet xs) xs := by
  intro x h
  cases x with
  | mk t v =>
    cases t with
    | lit => trivial
    | copy d k => exact List.mem_filterMap.mpr ⟨_,h,rfl⟩

theorem inMenu {ds : List Nat} {xs : List Tagged} {q : Cube} {k : Link}
    (allowed : Construct.allowed (· ∈ ds) xs) (ok : compile xs = some (q,k)) :
    (q,k) ∈ Alphabet.menu ds :=
  Alphabet.ordinary (stays allowed _ _ ok) (emitted xs _ _ ok)

theorem complete {ds : List Nat} {d : Nat} (existsD : d ∈ ds) (pos : 0 < d) (distinct : ds.Nodup)
    (q : Cube) (k : Link) :
    (q,k) ∈ Alphabet.menu ds ↔
      ∃ xs, Construct.allowed (· ∈ ds) xs ∧ compile xs = some (q,k) ∧
        xs.length ≤ 6 ∧ (xs.map fun x => x.1.size).sum ≤ 12 := by
  constructor
  · intro hit
    have ⟨finite,tag⟩ := (Alphabet.correct distinct).mp hit
    have ⟨size,cost,_⟩ := Construct.size d q k
    exact ⟨_,Construct.domain existsD finite k,Construct.realize pos q k tag,size,cost⟩
  · rintro ⟨xs,allowed,ok,_⟩
    exact inMenu allowed ok

end RCompress.Zstd.Backward
