import RCompress.Core.ScanBind

namespace RCompress.Wire.Scanner
variable {σ τ α β : Type}

def filterGate (f : α → Option β) : Gate σ α → Gate σ β
  | .need s => .need s
  | .accept x => match f x with
    | some y => .accept y
    | none => .reject
  | .reject => .reject

def filterMap (p : Scanner σ α) (f : α → Option β) : Scanner σ β where
  start := filterGate f p.start
  next t x := filterGate f (p.next t x)

theorem fromFilter (p : Scanner σ α) (f : α → Option β) (s : Gate σ α) (xs : Bytes) :
    (p.filterMap f).fromState (filterGate f s) xs =
    (p.fromState s xs).bind (fun (v,r) => (f v).map (·,r)) := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | need | reject => rfl
    | accept x => cases hit : f x <;> simp [filterGate,hit,accept_eq,reject_eq]
  | cons b bs ih =>
    cases s with
    | need t => exact ih _
    | reject => rfl
    | accept x => cases hit : f x <;> simp [filterGate,hit,accept_eq,reject_eq]

theorem filter_eq (p : Scanner σ α) (f : α → Option β) (xs : Bytes) :
    (p.filterMap f).read xs =
      (p.read xs).bind (fun (v,r) => (f v).map (·,r)) := fromFilter p f _ xs

theorem filter_iff {p : Scanner σ α} {f : α → Option β} {xs r : Bytes} {y : β} :
    (p.filterMap f).read xs = some (y,r) ↔ ∃ a, p.read xs = some (a,r) ∧ f a = some y := by
  rw [filter_eq,Option.bind_eq_some_iff]
  simp [Option.map_eq_some_iff,Prod.exists]
  grind

def pushGate (tag : σ → τ) : Gate σ α → Gate τ α
  | .reject => .reject
  | .accept a => .accept a
  | .need s => .need (tag s)

def embed (p : Scanner σ α) (tag : σ → τ) (project : τ → Option σ) : Scanner τ α where
  start := pushGate tag p.start
  next t x := match project t with
    | none => .reject
    | some s => pushGate tag (p.next s x)

theorem fromEmbed (p : Scanner σ α) {tag : σ → τ} {project : τ → Option σ}
    (retract : ∀ t, project (tag t) = some t) (s : Gate σ α) (xs : Bytes) :
    (p.embed tag project).fromState (pushGate tag s) xs = p.fromState s xs := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    cases s with
    | accept | reject => rfl
    | need t =>
      rw [pushGate,need_eq,need_eq]
      exact (by simpa only [embed,retract] using ih (p.next t x))

def onLeft (p : Scanner σ α) : Scanner (σ ⊕ τ) α :=
  p.embed Sum.inl (fun t => match t with | .inl s => some s | _ => none)

def onRight (p : Scanner τ α) : Scanner (σ ⊕ τ) α :=
  p.embed Sum.inr (fun t => match t with | .inr s => some s | _ => none)

@[simp] theorem left_eq (p : Scanner σ α) : (p.onLeft (τ := τ)).read = p.read := by
  funext xs
  apply fromEmbed p (tag := Sum.inl)
  intro s;rfl

@[simp] theorem right_eq (p : Scanner τ α) : (p.onRight (σ := σ)).read = p.read := by
  funext xs
  apply fromEmbed p (tag := Sum.inr)
  intro s;rfl

end RCompress.Wire.Scanner
