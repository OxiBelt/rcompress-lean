import RCompress.Formats.Container.Profiles.LatestSurvivor
import RCompress.Formats.Container.Profiles.PrunedDiagnostics

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

variable {σ τ : Type}

/-- Number of payload calls up to and including the first payload refusal. -/
def attempts (push : Handler σ) (z : σ) : List Located → Nat
  | [] => 0
  | x::xs =>
    match push z x with
    | none => 1
    | some u => 1 + attempts push u xs

def admitted (gate : Handler τ) (t : τ) : List Located → Nat
  | [] => 0
  | x::xs =>
    match gate t x with
    | none => 0
    | some v => 1 + admitted gate v xs

def calls (gate : Handler τ) (push : Handler σ) (t : τ) (z : σ) : List Located → Nat
  | [] => 0
  | x::xs =>
    match gate t x with
    | none => 0
    | some v =>
      match push z x with
      | none => 1
      | some u => 1 + calls gate push v u xs

theorem prefixCalls (gate : Handler τ) (push : Handler σ) (t : τ) (z : σ) (xs : List Located) :
    calls gate push t z xs = min (attempts push z xs) (admitted gate t xs) := by
  induction xs generalizing t z with
  | nil => rfl
  | cons x xs ih =>
    rw [calls,admitted,attempts]
    cases gate t x <;> cases push z x <;> simp [ih]

def continueWith (m : Monitor) (x : Located) : Option Monitor :=
  let t := m.update x
  if blocked t then none else some t

theorem onePrefix (p : Profile) (m : LayoutState) (xs : List Located) :
    admitted (LayoutState.attempt p) m xs = probes p m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [admitted,LayoutState.attempt,probes]
    by_cases dead : (LayoutState.step p m x).dead <;> simp [dead,ih]

theorem bothPrefix (m : Monitor) (xs : List Located) :
    admitted continueWith m xs = sharedProbes m xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [admitted,continueWith,sharedProbes]
    by_cases dead : blocked (m.update x) <;> simp [dead,ih]

theorem actualCalls (push : Handler σ) (m : Monitor) (z : σ) (xs : List Located) :
    calls continueWith push m z xs =
      max (calls (LayoutState.attempt relaxed) push (m.read relaxed) z xs)
        (calls (LayoutState.attempt other) push (m.read other) z xs) := by
  simp only [prefixCalls,onePrefix,bothPrefix,lastReach]

def togetherStep (gate : Handler τ) (push : Handler σ) : Handler (τ × σ) :=
  fun (t,z) x => (gate t x).bind (fun u => (push z x).map (u,·))

theorem implementation {α : Type} (h : Sink σ α) (p : Profile) :
    (guarded h).push = togetherStep continueWith h.push ∧
    (h.checked p).push = togetherStep (LayoutState.attempt p) h.push := by
  constructor
  · funext pair x
    obtain ⟨m,z⟩ := pair
    simp only [guarded,togetherStep,continueWith]
    by_cases dead : blocked (m.update x) <;> simp [dead]
  · funext pair x
    obtain ⟨m,z⟩ := pair
    simp only [Sink.checked,togetherStep]
    cases LayoutState.attempt p m x <;> cases h.push z x <;> rfl

end RCompress.Container.Profiles
