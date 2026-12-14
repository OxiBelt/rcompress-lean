import RCompress.Core.PeakOrder

namespace RCompress.SeriesCost
variable {α : Type}

def bill (price : α → Bill) : List α → Bill
  | [] => zero
  | x :: xs => plus (price x) (bill price xs)

inductive Uses : List (List α) → List α → Prop where
  | nil : Uses [] []
  | cons {x xs row rows} : x ∈ row → Uses rows xs → Uses (row::rows) (x::xs)

def schedule (price : α → Bill) (w : Nat) : List (List α) → Option (List α)
  | [] => some []
  | row :: rows => do
    let x ← pick price w row
    let xs ← schedule price w rows
    return x :: xs

def Fits (price : α → Bill) (w : Nat) (rows : List (List α)) (xs : List α) :=
  Uses rows xs ∧ (bill price xs).peak ≤ w

def Feasible (price : α → Bill) (rows : List (List α)) (c : Bill) :=
  ∃ xs, Uses rows xs ∧ bill price xs = c

def Efficient (price : α → Bill) (rows : List (List α)) (c : Bill) :=
  Feasible price rows c ∧ ∀ d, Feasible price rows d → Covers d c → d = c

variable {price : α → Bill} {w : Nat} {rows : List (List α)} {xs : List α} {c : Bill}

theorem best (got : schedule price w rows = some xs) :
    Fits price w rows xs ∧
      ∀ ys, Fits price w rows ys → Better (bill price xs) (bill price ys) := by
  induction rows generalizing xs with
  | nil =>
    cases got
    refine ⟨⟨.nil,Nat.zero_le _⟩,?_⟩
    intro ys fit
    cases fit.1
    exact Better.refl _
  | cons row rows ih =>
    rw [schedule] at got
    obtain ⟨x,px,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨rest,path,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    have one := pick_spec price w row
    rw [px] at one
    obtain ⟨⟨inside,limit⟩,optimal⟩ : Best price w row x := one
    obtain ⟨⟨used,ok⟩,later⟩ := ih path
    refine ⟨⟨.cons inside used,Nat.max_le.mpr ⟨limit,ok⟩⟩,?_⟩
    rintro ys ⟨choices,cap⟩
    cases choices with
    | @cons y tail _ _ mem tailOk =>
      obtain ⟨l,r⟩ := Nat.max_le.mp cap
      exact (optimal y ⟨mem,l⟩).join (later tail ⟨tailOk,r⟩)

theorem available (ok : Fits price w rows xs) : ∃ ys, schedule price w rows = some ys := by
  obtain ⟨used,cap⟩ := ok
  induction used with
  | nil => exact ⟨_,rfl⟩
  | @cons x xs row rows mem _ ih =>
    obtain ⟨l,r⟩ := Nat.max_le.mp cap
    obtain ⟨tail,yes⟩ := ih r
    have spec := pick_spec price w row
    cases e : pick price w row with
    | none =>
      rw [e] at spec
      exact False.elim (spec x ⟨mem,l⟩)
    | some y => exact ⟨y::tail,by simp [schedule,e,yes]⟩

theorem selected (got : schedule price w rows = some xs) :
    Efficient price rows (bill price xs) := by
  obtain ⟨⟨used,cap⟩,dominates⟩ := best got
  refine ⟨⟨_,used,rfl⟩,?_⟩
  rintro _ ⟨ys,ysValid,rfl⟩ le
  exact le.better.antisymm (dominates ys ⟨ysValid,Nat.le_trans le.2 cap⟩)

theorem recover (yes : Efficient price rows c) (got : schedule price c.peak rows = some xs) :
    bill price xs = c := by
  obtain ⟨⟨ys,ok,rfl⟩,optimal⟩ := yes
  obtain ⟨⟨used,limit⟩,best⟩ := best got
  exact optimal _ ⟨_,used,rfl⟩ ⟨(best ys ⟨ok,Nat.le_refl _⟩).1,limit⟩

theorem exact :
    (schedule price c.peak rows).map (bill price) = some c ↔ Efficient price rows c := by
  constructor
  · intro got
    obtain ⟨xs,yes,rfl⟩ := Option.map_eq_some_iff.mp got
    exact selected yes
  · intro yes
    obtain ⟨ys,ok,e⟩ := yes.1
    obtain ⟨xs,got⟩ := available (price := price) (w := c.peak)
      ⟨ok,by rw [e]; exact Nat.le_refl _⟩
    exact Option.map_eq_some_iff.mpr ⟨xs,got,recover yes got⟩

end RCompress.SeriesCost
