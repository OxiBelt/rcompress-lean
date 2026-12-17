import RCompress.Formats.Brotli.Segmentation.PrependCode

namespace RCompress.Brotli.Segment

/-- An independent finite search over paths. The integer is a
    characteristic bitset. A source outside the declared range
    cannot expand to a successor. -/
structure Graph (α : Type) where
  bound : Nat
  seed : Nat
  symbols : List α
  move : α → Nat → Nat

namespace Graph

variable {α : Type}

def gather {β : Type} (xs : List β) (f : β → Nat) :=
  xs.foldl (fun a x => a ||| f x) 0

theorem includes {β : Type} (xs : List β) (f : β → Nat) (q : Nat) :
    (gather xs f).testBit q ↔ ∃ x ∈ xs, (f x).testBit q = true := by
  have h (a : Nat) : (xs.foldl (fun b x => b ||| f x) a).testBit q ↔
      a.testBit q ∨ ∃ x ∈ xs, (f x).testBit q = true := by
    induction xs generalizing a with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or]
      simp [or_assoc]
  simpa [gather] using h 0

def advance (g : Graph α) (mask : Nat) :=
  gather (List.range g.bound) fun c =>
    if mask.testBit c then gather g.symbols (fun x => 2^(g.move x c)) else 0

def layer (g : Graph α) : Nat → Nat
  | 0 => 2^g.seed
  | k+1 => g.advance (g.layer k)

def through (g : Graph α) : Nat → Nat
  | 0 => g.layer 0
  | k+1 => g.through k ||| g.layer (k+1)

theorem step (g : Graph α) (mask q : Nat) :
    (g.advance mask).testBit q ↔
      ∃ c < g.bound, mask.testBit c = true ∧ ∃ x ∈ g.symbols, g.move x c = q := by
  rw [advance,includes]
  refine exists_congr fun c => ?_
  rw [List.mem_range]
  refine and_congr_right fun _ => ?_
  split
  next hit => simp [hit,includes,Nat.testBit_two_pow]
  next miss => simp [miss]

def code (g : Graph α) (xs : List α) := xs.foldr g.move g.seed

theorem layer_iff (g : Graph α)
    (limit : ∀ xs, (∀ x ∈ xs, x ∈ g.symbols) → g.code xs < g.bound) (n q : Nat) :
    (g.layer n).testBit q ↔
      ∃ xs, (∀ x ∈ xs, x ∈ g.symbols) ∧ xs.length = n ∧ g.code xs = q := by
  induction n generalizing q with
  | zero =>
    rw [layer,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro eq;subst q;exact ⟨[],by simp,rfl,rfl⟩
    · rintro ⟨xs,_,len,rfl⟩
      rw [List.length_eq_zero_iff.mp len];rfl
  | succ n ih =>
    rw [layer,step]
    constructor
    · rintro ⟨c,_,live,x,mem,rfl⟩
      obtain ⟨xs,ok,len,rfl⟩ := (ih c).mp live
      exact ⟨x::xs,List.forall_mem_cons.mpr ⟨mem,ok⟩,by simp [len],rfl⟩
    · rintro ⟨xs,ok,len,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨mem,tail⟩ := List.forall_mem_cons.mp ok
        exact ⟨_,limit xs tail,(ih _).mpr ⟨xs,tail,Nat.succ.inj len,rfl⟩,x,mem,rfl⟩

theorem through_iff (g : Graph α) (n q : Nat) :
    (g.through n).testBit q ↔ ∃ k ≤ n, (g.layer k).testBit q = true := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [through,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,le,h⟩|h)
      · exact ⟨_,by omega,h⟩
      · exact ⟨_,Nat.le_refl _,h⟩
    · rintro ⟨k,le,h⟩
      by_cases e : k = n+1
      · subst k;exact .inr h
      · exact .inl ⟨k,by omega,h⟩

end Graph

end RCompress.Brotli.Segment
