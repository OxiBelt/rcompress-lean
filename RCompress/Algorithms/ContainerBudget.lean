import RCompress.Formats.Container.Archive

namespace RCompress.Container

def Piece.declared : Piece → Nat
  | .content h _ input => h.codec.count.getD input.length
  | _ => 0

def declared (cs : List Located) := (cs.map fun c => c.chunk.value.declared).sum

variable {p : Policy} {s : Brotli.Standard} {m t : Machine} {k j pos : Nat} {v : Piece}
  {cs : List Located} {xs : Bytes} {a : Archive}

theorem Transition.balance (h : Transition p s m k pos v t j) :
    k = v.declared + j := by
  cases h with
  | pad | directory | footer => exact (Nat.zero_add k).symm
  | item dec _ =>
    have bound := dec.bounded
    rw [Piece.declared,bound.2]
    omega

theorem Run.balance (h : Run p s m k cs t j) : k = declared cs + j := by
  induction h with
  | nil => exact (Nat.zero_add _).symm
  | cons step _ ih =>
    rw [declared,List.map_cons,List.sum_cons]
    unfold declared at ih
    have := step.balance
    omega

/-- The number declared by the input alone is the exact total of newly
    materialized chunks, including hidden resources and metadata. -/
theorem Run.charge (h : Run p s m k cs t j) :
    Collection.mass t.collected.bank.chunks = Collection.mass m.collected.bank.chunks + declared cs := by
  have := h.balance
  have := h.cost
  omega

def preflight (p : Policy) (s : Brotli.Standard) (limit : Nat) (input : Bytes) : Option Archive := do
  let f ← inspect p.profile input
  let chunks := f.entries
  if declared chunks ≤ limit then
    let (m,_) ← execute p s {} limit chunks
    if m.finished then some m.exported else none
  else none

theorem preflight_eq (p : Policy) (s : Brotli.Standard) (k : Nat) (input : Bytes) :
    preflight p s k input = extract p s k input := by
  rw [preflight,extract]
  cases inspected : inspect p.profile input with
  | none => rfl
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rfl
    next tooLarge =>
      cases h : execute p s {} k f.entries with
      | none => rfl
      | some out =>
        obtain ⟨t,j⟩ := out
        have := (execute_iff.mp h).balance
        omega

theorem preflight_iff :
    preflight p s k xs = some a ↔ Represents p s k xs a := by rw [preflight_eq,extract_iff]

theorem Represents.materialized (h : Represents p s k xs a) :
    ∃ f, Structure p.profile f xs ∧ a.volume ≤ declared f.entries ∧ declared f.entries ≤ k := by
  obtain ⟨f,m,j,layout,run,_,rfl⟩ := h
  have price := run.balance
  have use := run.cost.2.1
  rw [show ({} : Machine).collected.volume = 0 from rfl] at use
  have small : m.exported.volume ≤ m.collected.volume := by
    simp only [Machine.exported,Archive.volume,List.map_reverse,List.sum_reverse,Collection.volume]
    exact Nat.le_add_right ..
  exact ⟨_,layout,by omega,by omega⟩

end RCompress.Container
