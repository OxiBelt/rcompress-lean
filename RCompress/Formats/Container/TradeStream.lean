import RCompress.Formats.Container.TradeOrder

namespace RCompress.Container.Placement.Trade

structure Pool where
  best : Best
  rest : List Cost

namespace Pool

def openAt (q : Best) (cap : Nat) : List Cost → Pool
  | [] => ⟨q,[]⟩
  | y::ys =>
    if y.queue ≤ cap then openAt (pick q y) cap ys
    else ⟨q,y::ys⟩

def expose (s : Pool) (x : Cost) := openAt s.best x.queue s.rest

def insert (s : Pool) (x : Cost) : Pool := {s with best := pick s.best x}

def Sorted (s : Pool) := s.rest.Pairwise (fun a b => a.queue ≤ b.queue)

def Pending (xs : List Cost) (x : Cost) := ∃ a ∈ xs, a.queue ≤ x.queue ∧ Less a x

def Threat (s : Pool) (x : Cost) := cheaper s.best x ∨ Pending s.rest x

theorem cons (x a : Cost) (xs : List Cost) :
    Pending (a::xs) x ↔ (a.queue ≤ x.queue ∧ Less a x) ∨ Pending xs x := by
  simp [Pending]

theorem keep (q : Best) (xs : List Cost) (cap : Nat) {x : Cost} (ge : cap ≤ x.queue) :
    (openAt q cap xs).Threat x ↔ (Pool.mk q xs).Threat x := by
  induction xs generalizing q with
  | nil => rfl
  | cons a as ih =>
    rw [openAt]
    split
    next fits =>
      rw [ih]
      simp only [Threat,cheaper_add,cons, show a.queue ≤ x.queue from Nat.le_trans fits ge,
        true_and,or_assoc]
    next => rfl

theorem exposed (s : Pool) (x y : Cost) (ge : x.queue ≤ y.queue) :
    (s.expose x).Threat y ↔ s.Threat y :=
  keep _ _ _ ge

theorem inserted (s : Pool) (x y : Cost) :
    (s.insert x).Threat y ↔ s.Threat y ∨ Less x y := by
  simp only [insert,Threat,cheaper_add,or_assoc,or_comm]

end Pool
end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade.Pool

theorem boundary (q : Best) (xs : List Cost) (cap : Nat)
    (ok : xs.Pairwise (fun a b => a.queue ≤ b.queue)) :
    (openAt q cap xs).Sorted ∧ ∀ y ∈ (openAt q cap xs).rest, cap < y.queue := by
  induction xs generalizing q with
  | nil => exact ⟨ok,by simp [openAt]⟩
  | cons a as ih =>
    rw [openAt]
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    split
    · exact ih _ tail
    next large =>
      refine ⟨List.pairwise_cons.mpr ⟨head,tail⟩,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl | next
      · omega
      · have := head y next;omega

theorem resolve {s : Pool} (ok : s.Sorted) (x : Cost) :
    cheaper (s.expose x).best x ↔ s.Threat x := by
  rw [← exposed s x x (Nat.le_refl _)]
  have rest := (boundary s.best s.rest x.queue ok).2
  constructor
  · exact Or.inl
  · rintro (yes|⟨y,h,le,_⟩)
    · exact yes
    · exact (Nat.not_le_of_lt (rest y h) le).elim

theorem stable {s : Pool} (ok : s.Sorted) (x : Cost) :
    ((s.expose x).insert x).Sorted := (boundary _ _ _ ok).1

theorem advance (s : Pool) {x y : Cost} (ordered : Before x y) (le : x.queue ≤ y.queue) :
    ((s.expose x).insert x).Threat y ↔ s.Threat y ∨ Beats x y := by
  rw [inserted,exposed _ _ _ le,earlier_test ordered,and_iff_right le]

end RCompress.Container.Placement.Trade.Pool

namespace RCompress.Container.Placement.Trade.Pool

theorem crossing {s : Pool} {x : Cost} (ok : s.Sorted)
    (new : s.best = none) (prior : ∀ y ∈ s.rest, Before y x) :
    cheaper (s.expose x).best x ↔ ∃ y ∈ s.rest, Beats y x := by
  rw [resolve ok,Threat,new]
  have no : cheaper none x = false := rfl
  rw [no]
  simp only [Bool.false_eq_true,false_or,Pending]
  exact exists_congr fun y => and_congr_right fun h => (earlier_test (prior y h)).symm

theorem hidden :
    let a : Cost := ⟨0,4,0⟩
    let b : Cost := ⟨0,0,0⟩
    let x : Cost := ⟨1,1,1⟩
    let state := Pool.mk none [a,b]
    Beats b x ∧ cheaper (state.expose x).best x = false := by
  simp [Beats,expose,openAt,cheaper]

end RCompress.Container.Placement.Trade.Pool
