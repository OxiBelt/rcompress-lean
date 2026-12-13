import RCompress.Algorithms.Buckets
import RCompress.Algorithms.SparseStep

namespace RCompress.Zstd.FSE.Sparse

def stride (precise : Bool) := if precise then 8 else 1

def key (precise : Bool) (a : Label) :=
  (4*a.total+a.run)*stride precise + a.head%stride precise

def policy (precise : Bool) (d : Nat) : Buckets.Policy Label :=
  ⟨4*(2^d+1)*stride precise,key precise,fun a => a.head + a.body⟩

def Beats (precise : Bool) (a b : Label) :=
  a.total = b.total ∧ a.run = b.run ∧ (precise = true → a.head%8 = b.head%8) ∧
    a.head + a.body ≤ b.head + b.body

variable {precise : Bool} {d : Nat} {a b c : Label}

theorem Beats.refl (precise : Bool) (a : Label) : Beats precise a a :=
  ⟨rfl,rfl,fun _ => rfl,Nat.le_refl _⟩

theorem Beats.trans (x : Beats precise a b) (y : Beats precise b c) : Beats precise a c :=
  ⟨x.1.trans y.1,x.2.1.trans y.2.1,fun p => (x.2.2.1 p).trans (y.2.2.1 p),
    Nat.le_trans x.2.2.2 y.2.2.2⟩

theorem inside (precise : Bool) (safe : a.total ≤ 2^d) (small : a.run < 4) :
    (policy precise d).key a < (policy precise d).slots := by
  cases precise <;> simp [policy,key,stride] <;> omega

theorem reduce (m : a.run < 4) (n : b.run < 4)
    (choice : Buckets.Dominates (policy precise d) a b) : Beats precise a b := by
  cases precise <;> simp [Buckets.Dominates,policy,key,stride,Beats] at * <;> omega

theorem Beats.step (h : Beats precise a b) (d : Nat) (e : Demand) (k : Nat) :
    Beats precise (extend d e a k) (extend d e b k) := by
  unfold extend
  rw [h.1,h.2.1]
  have le := h.2.2.2
  split
  · split
    · exact h
    · simp only [Beats]
      exact ⟨True.intro,True.intro,fun p => by rw [Nat.add_mod,_root_.Nat.add_mod _ b.head,
        h.2.2.1 p],by omega⟩
  · simp only [Beats]
    exact ⟨True.intro,True.intro,fun p => by rw [Nat.add_mod,_root_.Nat.add_mod _ b.head,
      h.2.2.1 p],by omega⟩

theorem Beats.bytes (h : Beats precise a b) (d : Nat) :
    a.price d ≤ b.price d + if precise then 0 else 1 := by
  unfold Label.price
  have := h.2.2.2
  cases precise with
  | false => simp;omega
  | true => have := h.2.2.1 rfl;simp;omega

end RCompress.Zstd.FSE.Sparse
