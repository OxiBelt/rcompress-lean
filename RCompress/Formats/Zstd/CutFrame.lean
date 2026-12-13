import RCompress.Cost.RetentionFloor

namespace RCompress.Zstd.Huffman

instance : DecidableEq Book := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩
  rw [Book.mk.injEq]
  infer_instance

end RCompress.Zstd.Huffman

namespace RCompress.Zstd.Schedule
open Retention

abbrev Guide := Cut.Guide Tree Write

def guided (strong : Bool) (lib : Library) (src : Group.Source) (b : Nat) :
    Bytes → Nat → List Guide
  | xs,0 => [advise strong lib src true xs]
  | xs,n+1 =>
    let part := xs.splitAt b
    advise strong lib src false part.1 :: guided strong lib src b part.2 n

def setup (strong : Bool) (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :=
  let b := Group.width n
  guided strong lib src b xs (Group.turns xs b)

theorem guided_eq (strong : Bool) (lib : Library) (src : Group.Source) (b : Nat)
    (xs : Bytes) (n : Nat) :
    (guided strong lib src b xs n).map Cut.Guide.row = chunks lib src b xs n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [guided,chunks,List.map_cons]
    exact congrArg (List.cons _) (ih _)

theorem setup_eq (strong : Bool) (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :
    (setup strong lib src n xs).map Cut.Guide.row = prepare lib src n xs := guided_eq ..

/-- The cache is an implementation choice. Its key need not be a
    member of any menu. -/
def fast (shared : Tree) (gs : List Guide) :=
  let q := Cut.query gs shared none
  (q.1.trace (gs.map Cut.Guide.row) none,q.2)

def accelerated (strong : Bool) (shared : Tree) (lib : Library)
    (src : Group.Source) (n : Nat) (xs : Bytes) :=
  render (fast shared (setup strong lib src n xs)).1

theorem identical (strong : Bool) (shared : Tree) (lib : Library) (src : Group.Source)
    (n : Nat) (xs : Bytes) :
    accelerated strong shared lib src n xs = frame lib src n xs := by
  simp only [accelerated,fast,Cut.same,setup_eq,frame,choose]

theorem limit (strong : Bool) (shared : Tree) (lib : Library) (src : Group.Source)
    (n : Nat) (xs : Bytes) :
    (fast shared (setup strong lib src n xs)).2 ≤
      work (prepare lib src n xs) + (if shared.isNone then 0 else (prepare lib src n xs).length) := by
  have bound := Cut.extra (setup strong lib src n xs) shared none
  have same := congrArg List.length (setup_eq strong lib src n xs)
  rw [List.length_map] at same
  rw [setup_eq,same] at bound
  cases shared <;> simpa only [fast,Option.isNone,reduceCtorEq,↓reduceIte,Bool.false_eq_true] using bound

def common (xs : Bytes) : Tree :=
  if Huffman.Training.varied xs then some (Huffman.Training.book xs) else none

def global (src : Group.Source) (n : Nat) (xs : Bytes) :=
  let candidates := trained xs
  let c := candidates.head?.map Seed.book
  let library := fun ys => pair ys ++ candidates
  accelerated true c library src n xs

theorem global_eq (src : Group.Source) (n : Nat) (xs : Bytes) :
    global src n xs = frame (augmented xs) src n xs := identical ..

end RCompress.Zstd.Schedule
