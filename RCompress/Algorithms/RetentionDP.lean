import RCompress.Spec.Retention

namespace RCompress.Retention
variable {S V : Type}

/-- Cached best replacement independent of all earlier states. -/
structure Stage (S V : Type) where
  hold : S → Payload V
  best : Option (Quote S V)

def pick (free : Option (Quote S V)) (base : Quote S V) :=
  match free with
  | none => base
  | some q => if q.cost < base.cost then q else base

def ask : List (Stage S V) → S → Quote S V
  | [],_ => ⟨0,0,[]⟩
  | r::rs,s => pick r.best ((ask rs s).stay (r.hold s).fee)

def alternatives (r : Row S V) (compiled : List (Stage S V)) :=
  r.menu.map fun a => (ask compiled a.state).change a

def build : List (Row S V) → List (Stage S V)
  | [] => []
  | r::rs =>
    let tail := build rs
    ⟨r.hold,(alternatives r tail).minOn? Quote.cost⟩ :: tail

def solve (rs : List (Row S V)) (s : S) := ask (build rs) s

variable {rs : List (Row S V)} {s : S} {r : Row S V}

theorem equation (r : Row S V) (rs : List (Row S V)) (s : S) :
    solve (r::rs) s = pick ((alternatives r (build rs)).minOn? Quote.cost)
      ((solve rs s).stay (r.hold s).fee) := rfl

theorem chosen (options : List (Quote S V)) (base : Quote S V) :
    let q := pick (options.minOn? Quote.cost) base
    (q = base ∨ q ∈ options) ∧ q.cost ≤ base.cost ∧ ∀ y ∈ options, q.cost ≤ y.cost := by
  by_cases empty : options = []
  · subst options;simp [pick]
  · have optimal (y : Quote S V) (m : y ∈ options) :=
      List.apply_minOn_le_of_mem (f := Quote.cost) m
    rw [List.minOn?_eq_some_minOn empty]
    simp only [pick]
    split
    · exact ⟨.inr List.minOn_mem,by omega,optimal⟩
    · exact ⟨.inl rfl,Nat.le_refl _,fun y m => Nat.le_trans (by omega) (optimal y m)⟩

theorem valid (rs : List (Row S V)) (s : S) : (solve rs s).Valid rs s := by
  induction rs generalizing s with
  | nil => exact ⟨.nil _,rfl,Nat.le_refl _⟩
  | cons r rs ih =>
    rw [equation]
    have result := (chosen (alternatives r (build rs)) ((solve rs s).stay (r.hold s).fee)).1
    rcases result with eq|mem
    · rw [eq];exact Quote.held (ih s) r
    · obtain ⟨a,m,eq⟩ := List.mem_map.mp mem
      rw [← eq];exact Quote.changed (ih a.state) m s

theorem optimal {path : List (Action S V)} (ok : Walk rs s path) :
    (solve rs s).cost ≤ bill path := by
  induction ok with
  | nil => exact Nat.le_refl _
  | @step s a r rs tail origin legal ih =>
    rw [equation,bill_step]
    have result := (chosen (alternatives r (build rs)) ((solve rs s).stay (r.hold s).fee)).2
    rcases origin with rfl|mem
    · exact Nat.le_trans result.1 (Nat.add_le_add (Nat.le_refl _) ih)
    · have prefer := result.2 _ (List.mem_map.mpr ⟨a,mem,rfl⟩)
      exact Nat.le_trans prefer (Nat.add_le_add (Nat.le_refl _) ih)

theorem exact (rs : List (Row S V)) (s : S) :
    let q := solve rs s
    q.trace rs s ∈ enumerate rs s ∧
      bill (q.trace rs s) = q.cost ∧ ∀ a ∈ enumerate rs s, q.cost ≤ bill a :=
  ⟨enumerated.mpr (valid rs s).1,(valid rs s).2.1,fun _ m => optimal (enumerated.mp m)⟩

end RCompress.Retention
