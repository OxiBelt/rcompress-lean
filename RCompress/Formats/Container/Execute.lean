import RCompress.Formats.Container.Connection
import RCompress.Algorithms.RepeatMask

namespace RCompress.Container

structure Machine where
  collected : Collection := {}
  live : Live := none

def Machine.halt (m : Machine) : Machine := {m with live := none}

def Machine.Final (m : Machine) := Stopped m.live ∧ m.collected.Approved

def Machine.finished (m : Machine) := stopped m.live && Repeats.ready m.collected

theorem Machine.finished_iff {m : Machine} : m.finished = true ↔ m.Final := by
  rw [finished,Bool.and_eq_true,stopped_iff,Repeats.ready_iff,Final]

inductive Transition (p : Policy) (s : Brotli.Standard) (m : Machine) (k pos : Nat) :
    Piece → Machine → Nat → Prop where
  | pad {n} : Transition p s m k pos (.padding n) m k
  | directory {d} : Stopped m.live → Transition p s m k pos (.directory d) m.halt k
  | footer {f} : Stopped m.live → Transition p s m k pos (.footer f) m.halt k
  | item {h : Header} {raw xs next out collected} :
    Decode p s m.collected.bank pos h.kind m.live k xs h.codec next out →
    Collection.Accepts p.key m.collected ⟨pos,h,out⟩ collected →
    Transition p s m k pos (.content h raw xs) ⟨collected,next⟩ (k-out.length)

def transition (p : Policy) (s : Brotli.Standard) (m : Machine) (k pos : Nat) (v : Piece) :
    Option (Machine × Nat) := do
  match v with
  | .padding _ => return (m,k)
  | .directory _ | .footer _ =>
    if stopped m.live then some (m.halt,k) else none
  | .content h _ input =>
    let (next,out) ← decodeItem p s m.collected.bank pos h.kind m.live k input h.codec
    let collected ← m.collected.add p.key ⟨pos,h,out⟩
    return (⟨collected,next⟩,k-out.length)

variable {p : Policy} {s : Brotli.Standard} {m t u : Machine} {k j pos : Nat} {value : Piece}
    {left right cs : List Located}

theorem transition_iff : transition p s m k pos value = some (t,j) ↔
    Transition p s m k pos value t j := by
  constructor
  · intro h
    cases value with
    | padding => cases h;exact .pad
    | directory =>
      rw [transition] at h
      split at h
      next endOk => cases h;exact .directory (stopped_iff.mp endOk)
      next => contradiction
    | footer =>
      rw [transition] at h
      split at h
      next endOk => cases h;exact .footer (stopped_iff.mp endOk)
      next => contradiction
    | content =>
      obtain ⟨⟨_,_⟩,decoded,sub⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,added,eq⟩ := Option.bind_eq_some_iff.mp sub
      cases eq
      exact .item (decodeItem_iff.mp decoded) (Collection.add_iff.mp added)
  · intro spec
    cases spec with
    | pad => rfl
    | directory stop | footer stop => simp [transition,stopped_iff.mpr stop]
    | item dec new => simp [transition,decodeItem_iff.mpr dec,Collection.add_iff.mpr new]

theorem Transition.cost (ok : Transition p s m k pos value t j) :
    j ≤ k ∧ t.collected.volume + j ≤ m.collected.volume + k ∧
    Collection.mass t.collected.bank.chunks + j = Collection.mass m.collected.bank.chunks + k := by
  cases ok with
  | pad | directory | footer => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
  | item dec next =>
    have used := next.budget
    dsimp only at used
    have := dec.bounded.1
    simp only [next.history,Collection.mass,List.map_cons,List.sum_cons]
    omega

inductive Run (p : Policy) (s : Brotli.Standard) : Machine → Nat → List Located → Machine → Nat → Prop where
  | nil {m : Machine} {k : Nat} : Run p s m k [] m k
  | cons {m : Machine} {k : Nat} {t : Machine} {j : Nat} {u : Machine} {i : Nat} {a : Located} {as} : Transition p s m k a.offset a.chunk.value t j →
      Run p s t j as u i → Run p s m k (a::as) u i

def execute (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat) :
    List Located → Option (Machine × Nat)
  | [] => some (m,k)
  | c::cs => do
    let (t,j) ← transition p s m k c.offset c.chunk.value
    execute p s t j cs

theorem execute_iff : execute p s m k cs = some (t,j) ↔ Run p s m k cs t j := by
  constructor
  · intro got
    induction cs generalizing m k with
    | nil => cases got;exact .nil
    | cons c cs ih =>
      obtain ⟨⟨_,_⟩,step,sub⟩ := Option.bind_eq_some_iff.mp got
      exact .cons (transition_iff.mp step) (ih sub)
  · intro h
    induction h with
    | nil => rfl
    | cons step _ ih => simp [execute,transition_iff.mpr step,ih]

theorem execute_append (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat)
    (a b : List Located) :
    execute p s m k (a ++ b) =
      (execute p s m k a).bind (fun (t,j) => execute p s t j b) := by
  induction a generalizing m k with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,execute,execute]
    simp only [Option.bind_eq_bind,Option.bind_assoc]
    cases transition p s m k c.offset c.chunk.value with
    | none => rfl
    | some z => obtain ⟨_,_⟩ := z; exact ih ..

theorem Run.cost (ok : Run p s m k cs t j) :
    j ≤ k ∧ t.collected.volume + j ≤ m.collected.volume + k ∧
    Collection.mass t.collected.bank.chunks + j = Collection.mass m.collected.bank.chunks + k := by
  induction ok with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
  | cons step _ ih => have := step.cost;omega

end RCompress.Container
