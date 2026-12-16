import RCompress.Formats.Deflate.Coupled.WindowFrontier

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

structure Summary where
  n : Nat := 0
  tall : Nat := 0
  windows : Range := {}
  deriving Repr, DecidableEq

def Summary.add (s : Summary) (x : UInt8) : Summary :=
  ⟨s.n+1,s.tall+(if 144 ≤ x.toNat then 1 else 0),narrow s.windows x⟩

def Summary.join (s t : Summary) : Summary :=
  ⟨s.n+t.n,s.tall+t.tall,s.windows.meet t.windows⟩

def measure (xs : Bytes) := xs.foldl Summary.add ({} : Summary)

theorem meet_unit (p : Range) : p.meet {} = p := by
  cases p with
  | mk u v =>
    simp [Range.meet]
    apply Fin.ext
    change min v.val 241 = v.val
    omega

theorem meet_assoc (p q r : Range) :
    (p.meet q).meet r = p.meet (q.meet r) := by
  simp [Range.meet,Nat.min_assoc,Nat.max_assoc]

theorem combine (p : Range) (xs : Bytes) :
    xs.foldl narrow p = p.meet (bounds xs) := by
  have aux (p q : Range) :
      xs.foldl narrow (p.meet q) = p.meet (xs.foldl narrow q) := by
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,narrow,narrow,meet_assoc,ih]
  rw [bounds,← aux,meet_unit]

theorem measure_eq (xs : Bytes) : measure xs = ⟨xs.length,expensive xs,bounds xs⟩ := by
  suffices ∀ s : Summary, xs.foldl Summary.add s =
      ⟨s.n+xs.length,s.tall+expensive xs,xs.foldl narrow s.windows⟩ by
    simpa [measure,bounds] using this {}
  induction xs with
  | nil => intro s;cases s;simp [expensive]
  | cons x xs ih =>
    intro s
    simp only [List.foldl_cons,ih,Summary.add,List.length_cons,expensive,
      List.countP_cons,decide_eq_true_eq,Summary.mk.injEq,and_true]
    omega

theorem merge (xs ys : Bytes) : measure (xs++ys) = (measure xs).join (measure ys) := by
  have b : bounds (xs++ys) = (bounds xs).meet (bounds ys) := by
    rw [bounds,List.foldl_append,combine]
    rfl
  simp only [measure_eq,List.length_append,expensive,List.countP_append,b,Summary.join]

theorem regroup (chunks : List Bytes) :
    measure chunks.flatten = (chunks.map measure).foldr Summary.join {} := by
  induction chunks with
  | nil => rfl
  | cons xs more ih => rw [List.flatten_cons,merge,ih];rfl

end RCompress.Deflate.Coupled.Nibble
