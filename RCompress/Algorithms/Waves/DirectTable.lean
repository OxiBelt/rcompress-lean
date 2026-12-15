import RCompress.Algorithms.Waves.DirectRows

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} [DecidableEq σ]

abbrev Table (σ τ : Type) := Array (List (Row σ τ))

def fetch (n : Nat) (q : Table σ τ) (i : Nat) := q[n-i]?.getD []

def build (g : Tariff σ τ) (a : Graph) (w cap : Nat) : Nat → Table σ τ
  | 0 => #[[Row.empty g]]
  | d+1 =>
    let prev := build g a w cap d
    let i := a.input.size-(d+1)
    prev.push (step g a w cap i (fetch a.input.size prev))

def initial (g : Tariff σ τ) (a : Graph) (w cap i : Nat) :=
  fetch a.input.size (build g a w cap (a.input.size-i)) i

def search (g : Tariff σ τ) (a : Graph) (w cap i : Nat) :=
  finish g (initial g a w cap i)

theorem length (g : Tariff σ τ) (a : Graph) (w cap n : Nat) :
    (build g a w cap n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build,Array.size_push,ih]

theorem fetch_eq (g : Tariff σ τ) (a : Graph) (w cap : Nat) {d i : Nat}
    (filled : d ≤ a.input.size) (need : a.input.size-i ≤ d) :
    fetch a.input.size (build g a w cap d) i = solved g a w cap i := by
  induction d generalizing i with
  | zero =>
    have low : a.input.size ≤ i := by omega
    rw [recurrence,step,ite_eq_right (Nat.not_lt_of_ge low),fetch,Nat.sub_eq_zero_of_le low]
    rfl
  | succ d ih =>
    rw [fetch,build,Array.getElem?_push,length]
    split
    next eq =>
      have whereAt : a.input.size-(d+1) = i := by omega
      rw [whereAt,recurrence g a w cap i]
      exact same _ _ _ (fun j lt _ _ => ih (i := j) (by omega) (by omega))
    next neq => exact ih (i := i) (by omega) (by omega)

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} [DecidableEq σ] {w cap i : Nat} {a : Graph} {g : Tariff σ τ}

theorem initial_eq (g : Tariff σ τ) (a : Graph) (w cap i : Nat) :
    initial g a w cap i = solved g a w cap i :=
  fetch_eq g a w cap (Nat.sub_le ..) (Nat.le_refl _)

theorem stored (g : Tariff σ τ) (a : Graph) (wide : 0 < w) (cap i : Nat) :
    (Row.order σ τ).Frontier (Viable g a w cap i) (initial g a w cap i) := by
  rw [initial_eq,solved]
  exact tree_ok g a wide _ (by omega)

theorem answer (g : Tariff σ τ) (a : Graph) (wide : 0 < w) (cap i : Nat) :
    Answer g (a.Route i) w cap (search g a w cap i) :=
  recover (sound a i) wide (stored g a wide cap i)

theorem optimal (wide : 0 < w) {x : Price} :
    x ∈ (search g a w cap i).map Solution.price ↔ Efficient g (a.Route i) w cap x :=
  (answer g a wide _ _).exact

theorem oracle (wide : 0 < w) {x : Price} :
    x ∈ (search g a w cap i).map Solution.price ↔
      x ∈ Oracle.pareto (Oracle.raw g (paths a i) w cap) :=
  Oracle.compare (fun _ => paths_iff) (answer g a wide _ _)

theorem replay_at (wide : 0 < w) {x : Solution σ τ} (hit : x ∈ search g a w cap i) :
    x.run w cap (before a.input i) = some (remaining a.input i) ∧
      Rebase.demand (Shortcut.program cap x.tokens) ≤ cap := by
  have ok := (answer g a wide _ _).valid _ hit
  exact ok.execute (Graph.legal_route ok.1)

end RCompress.LZ.Wave.Joint
