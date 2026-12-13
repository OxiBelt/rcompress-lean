import RCompress.Cost.SparseWork

namespace RCompress.Zstd.FSE.Sparse

def totalBits (q : Label) := q.head + q.body

/-- Extra bits to raise a header to the residue of the other. -/
def extra (x y : Nat) := (y%8+8-x%8)%8

def better (x y : Label) := totalBits x + extra x.head y.head ≤ totalBits y

instance (x y : Label) : Decidable (better x y) := by unfold better;infer_instance

/-- Exact for every pair of independent continuation phases. -/
theorem every (x y : Label) : better x y ↔
    ∀ h t, aligned h t x.head x.body ≤ aligned h t y.head y.body := by
  constructor
  · intro ok h t
    unfold better extra totalBits at ok
    unfold aligned
    omega
  · intro h
    have worst := h (7-y.head%8) (7-y.body%8)
    unfold aligned at worst
    unfold better extra totalBits
    omega

def Dominates (a b : Label) :=
  a.total = b.total ∧ a.run = b.run ∧ better a b

instance (a b : Label) : Decidable (Dominates a b) := by unfold Dominates;infer_instance

variable {a b c : Label}

theorem Dominates.refl (x : Label) : Dominates x x :=
  ⟨rfl,rfl,(every x x).mpr (fun _ _ => Nat.le_refl _)⟩

theorem Dominates.trans (x : Dominates a b) (y : Dominates b c) : Dominates a c :=
  ⟨x.1.trans y.1,x.2.1.trans y.2.1,(every ..).mpr fun h t =>
    Nat.le_trans ((every ..).mp x.2.2 h t) ((every ..).mp y.2.2 h t)⟩

theorem Dominates.price (x : Dominates a b) (d : Nat) : a.price d ≤ b.price d := by
  have ok := (every ..).mp x.2.2 11 (2*d)
  unfold aligned at ok
  unfold Label.price;omega

theorem forward {x y : Label} (ok : better x y)
    {a b : Label} (h t : Nat)
    (e1 : a.head = h+x.head) (e2 : b.head = h+y.head)
    (f1 : a.body = t+x.body) (f2 : b.body = t+y.body) : better a b := by
  apply (every ..).mpr
  intro m n
  have le := (every ..).mp ok (m+h) (n+t)
  unfold aligned at le ⊢
  rw [e1,e2,f1,f2];omega

theorem Dominates.step (x : Dominates a b) (d : Nat) (e : Demand) (k : Nat) :
    Dominates (extend d e a k) (extend d e b k) := by
  rw [extend,extend,x.1,x.2.1]
  split
  · split
    · exact x
    · exact ⟨rfl,rfl,forward x.2.2 (toll b.total b.run) 0 rfl rfl
        (Nat.zero_add _).symm (Nat.zero_add _).symm⟩
  · exact ⟨rfl,rfl,forward x.2.2 _ _ rfl rfl rfl rfl⟩

theorem comparable (h : a.total = b.total) (q : a.run = b.run) (same : a.head%8 = b.head%8) :
    Dominates a b ∨ Dominates b a := by
  unfold Dominates better totalBits extra
  omega

end RCompress.Zstd.FSE.Sparse
