import RCompress.Algorithms.Waves.DirectPaths

namespace RCompress.LZ.Wave.Joint

abbrev Lookup (σ τ : Type) := Nat → List (Row σ τ)

variable {σ τ : Type}

/-- Prepend one physical token, admitting every coding choice. -/
def proposals (g : Tariff σ τ) (w cap i : Nat) (read : Lookup σ τ) (t : Token) :=
  if fits cap t then (read (i+t.size)).flatMap fun y =>
    (g.offers t y.code.state).map (Row.prepend w cap t y)
  else []

def expand (g : Tariff σ τ) (a : Graph) (w cap i : Nat) (read : Lookup σ τ) :=
  (a.edges i).flatMap (proposals g w cap i read)

variable {g : Tariff σ τ} {a : Graph} {w cap i : Nat} {read : Lookup σ τ}
    {x : Row σ τ} {t : Token}

theorem proposal :
    x ∈ proposals g w cap i read t ↔
      fits cap t ∧ ∃ y ∈ read (i+t.size),
        ∃ o ∈ g.offers t y.code.state, Row.prepend w cap t y o = x := by
  rw [proposals]
  split
  next yes => simp only [List.mem_flatMap,List.mem_map,yes,true_and]
  next no => simp [no]

theorem expansions :
    x ∈ expand g a w cap i read ↔
      ∃ t, a.Allowed i t ∧ fits cap t ∧ ∃ y ∈ read (i+t.size),
        ∃ o ∈ g.offers t y.code.state, Row.prepend w cap t y o = x := by
  simp only [expand,List.mem_flatMap,proposal,Graph.edges_iff]

variable [DecidableEq σ]

def Ready (g : Tariff σ τ) (a : Graph) (w cap i : Nat) (read : Lookup σ τ) :=
  ∀ j, i < j → j ≤ a.input.size →
    (Row.order σ τ).Frontier (Viable g a w cap j) (read j)

theorem valid (available : Ready g a w cap i read) (hit : x ∈ expand g a w cap i read) :
    Viable g a w cap i x := by
  obtain ⟨t,edge,ok,y,yes,o,offer,rfl⟩ := expansions.mp hit
  have moved := edge.1.move
  have previous := available (i+t.size) (by omega) moved.2
  exact next edge ok (previous.valid y yes) offer

theorem substitution (wide : 0 < w) (live : i < a.input.size)
    (available : Ready g a w cap i read) (ok : Viable g a w cap i x) :
    ∃ y ∈ expand g a w cap i read, Row.le y x := by
  obtain ⟨t,edge,room,z,viable,o,offer,rfl⟩ := unfoldRow live ok
  have moved := edge.1.move
  have previous := available (i+t.size) (by omega) moved.2
  obtain ⟨u,seen,lower⟩ := previous.covers _ viable
  have good := (previous.valid _ seen).good wide
  obtain ⟨can,le⟩ := Row.earlier (x := u) (y := z) lower good (viable.good wide) edge.1 cap offer
  exact ⟨_,expansions.mpr ⟨t,edge,room,u,seen,o,can,rfl⟩,le⟩

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint

theorem product {α β : Type} (f : α → List β) {n : Nat} (xs : List α)
    (short : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp short
    have low := ih tail
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

variable {σ τ : Type} {g : Tariff σ τ} {a : Graph} {w cap i rows choices : Nat}
    {read : Lookup σ τ}

theorem size (width : ∀ j, i < j → j ≤ a.input.size → (read j).length ≤ rows)
    (branch : ∀ t s, (g.offers t s).length ≤ choices) :
    (expand g a w cap i read).length ≤ (a.edges i).length * (rows*choices) := by
  rw [expand]
  apply product
  intro t hit
  rw [proposals]
  split
  next room =>
    have move := (Graph.edges_iff.mp hit).1.move
    have bound := width (i+t.size) (by omega) move.2
    refine Nat.le_trans (product _ _ ?_) (Nat.mul_le_mul_right choices bound)
    intro z _
    rw [List.length_map]
    exact branch _ _
  next => exact Nat.zero_le _

end RCompress.LZ.Wave.Joint
