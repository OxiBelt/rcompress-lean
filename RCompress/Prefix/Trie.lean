import RCompress.Core.Fields

namespace RCompress.PrefixCode
open Wire

inductive Tree where
  | empty
  | leaf (symbol : Nat)
  | node (left right : Tree)
  deriving Repr, Inhabited

namespace Tree

def child (t : Tree) (bit : Bool) : Tree :=
  match t with
  | .node l r => if bit then r else l
  | _ => .empty

def Has (t : Tree) (s : Nat) : Bits → Prop
  | [] => t = .leaf s
  | b :: bs => (t.child b).Has s bs

def read (t : Tree) : Reader Nat
  | [] => match t with
    | .leaf s => some (s,[])
    | _ => none
  | b :: bs => match t with
    | .empty => none
    | .leaf s => some (s,b :: bs)
    | .node l r => (if b then r else l).read bs

variable {t : Tree} {s x : Nat} {bs xs : Bits}

@[simp] theorem empty_has : ¬ Has .empty x bs := by
  induction bs <;> simp [Has,child, *]

theorem read_exact (t : Tree) : Exact t.read t.Has := by
  intro bs x rest
  induction bs generalizing t with
  | nil =>
    constructor
    · intro e
      cases t with
      | leaf a => cases e; exact ⟨[],rfl,rfl⟩
      | _ => contradiction
    · rintro ⟨front,h,eq⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
      rw [Has] at h
      rw [h]
      rfl
  | cons b bs ih =>
    cases t with
    | empty => simp [read]
    | leaf s =>
      constructor
      · intro e
        cases e
        exact ⟨[],rfl,rfl⟩
      · rintro ⟨(_|⟨a,front⟩),h,eq⟩
        · simp [Has] at h
          simp [read,h]; exact eq
        · simp [Has,child] at h
    | node l r =>
      rw [read,ih]
      constructor
      · rintro ⟨front,h,rfl⟩
        exact ⟨b :: front,h,rfl⟩
      · rintro ⟨(_|⟨a,front⟩),h,eq⟩
        · contradiction
        · rw [List.cons_append] at eq
          obtain ⟨rfl,equal⟩ := List.cons.inj eq
          exact ⟨front,h,equal⟩

/-- Inserting into an empty branch creates exactly the missing path.
    On a collision the new leaf has priority. Successful construction
    below requires a prefix-free entry set and never loses a leaf. -/
def insert (t : Tree) (x : Nat) : Bits → Tree
  | [] => .leaf x
  | false :: bs => .node ((t.child false).insert x bs) (t.child true)
  | true :: bs => .node (t.child false) ((t.child true).insert x bs)

theorem insert_self (t : Tree) (x : Nat) (bs : Bits) : (t.insert x bs).Has x bs := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [insert,Has,child,ih]

theorem insert_only (h : (t.insert x xs).Has s bs) :
    (x = s ∧ xs = bs) ∨ t.Has s bs := by
  induction xs generalizing t bs with
  | nil =>
    cases bs with
    | nil => exact Or.inl ⟨by simpa [insert,Has] using h,rfl⟩
    | cons => simp [insert,Has,child] at h
  | cons b xs ih =>
    cases bs with
    | nil => cases b <;> simp [insert,Has] at h
    | cons a bs =>
      cases b <;> cases a <;> simp only [insert,Has,child,Bool.false_eq_true,↓reduceIte] at h ⊢
      · simpa using ih h
      · exact Or.inr h
      · exact Or.inr h
      · simpa using ih h

theorem insert_keeps (h : t.Has s bs) (l : ¬ List.IsPrefix xs bs)
    (r : ¬ List.IsPrefix bs xs) : (t.insert x xs).Has s bs := by
  induction xs generalizing t bs with
  | nil => exact False.elim (l (List.nil_prefix))
  | cons b xs ih =>
    cases bs with
    | nil => exact False.elim (r (List.nil_prefix))
    | cons a bs =>
      cases b <;> cases a <;> simp [insert,Has,child] at h l r ⊢ <;>
        first | exact h | exact ih h l r

def compile : List (Nat × Bits) → Tree
  | [] => .empty
  | (s,bs) :: entries => (compile entries).insert s bs

def Free (entries : List (Nat × Bits)) :=
  ∀ x a, (x,a) ∈ entries → ∀ y b, (y,b) ∈ entries → List.IsPrefix a b → x = y ∧ a = b

theorem compile_iff {entries : List (Nat × Bits)} (free : Free entries) :
    (compile entries).Has s bs ↔ (s,bs) ∈ entries := by
  induction entries with
  | nil => simp [compile]
  | cons entry entries ih =>
    obtain ⟨x,xs⟩ := entry
    have tail : Free entries := fun _ _ a _ _ b =>
      free _ _ (List.mem_cons_of_mem _ a) _ _ (List.mem_cons_of_mem _ b)
    rw [compile]
    constructor
    · intro h
      rcases insert_only h with ⟨rfl,rfl⟩ | kept
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ((ih tail).mp kept)
    · intro mem
      by_cases eq : (s,bs) = (x,xs)
      · cases eq
        exact insert_self ..
      have first := List.mem_cons_self (a := (x,xs)) (l := entries)
      have h := (ih tail).mpr ((List.mem_cons.mp mem).resolve_left eq)
      apply insert_keeps h
      · intro p
        have agree := free _ _ first _ _ mem p
        exact eq (Prod.ext agree.1.symm agree.2.symm)
      · intro p
        have agree := free _ _ mem _ _ first p
        exact eq (Prod.ext agree.1 agree.2)

theorem compile_exact {entries : List (Nat × Bits)} (free : Free entries) :
    Exact (compile entries).read (fun x a => (x,a) ∈ entries) := by
  intro bs x rest
  rw [read_exact]
  simp only [compile_iff free]

end Tree
end RCompress.PrefixCode
