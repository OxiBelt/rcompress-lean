import RCompress.Checksum.Highway.Stream

namespace RCompress.Highway

/-- Transpose the four-lane state into two independent two-lane
    states. This factorization ends before final permutation rounds. -/
structure Half where
  x : Pair
  y : Pair
  u : Pair
  v : Pair
  deriving Repr, DecidableEq, BEq

def State.left (s : State) : Half := ⟨s.x.left,s.y.left,s.u.left,s.v.left⟩
def State.right (s : State) : Half := ⟨s.x.right,s.y.right,s.u.right,s.v.right⟩
def combine (a b : Half) : State := ⟨join a.x b.x,join a.y b.y,join a.u b.u,join a.v b.v⟩

def add (a b : Pair) : Pair := ⟨a.low+b.low,a.high+b.high⟩
def cross (u a b : Pair) : Pair :=
  ⟨u.low ^^^ multiply a.low b.low,u.high ^^^ multiply a.high b.high⟩

def lower (s : Half) (p : Pair) : Half :=
  let u := add (add s.y p) s.u
  let v := add s.x s.v
  let a := add v (zipper u)
  ⟨a,add u (zipper a),cross s.u u s.x,cross s.v v u⟩

theorem left_eq (s : State) (p : Lanes) :
    (update s p).left = lower s.left p.left := rfl

theorem right_eq (s : State) (p : Lanes) :
    (update s p).right = lower s.right p.right := rfl

theorem independent (s : State) (a b : Pair) :
    update s (join a b) = combine (lower s.left a) (lower s.right b) := rfl

theorem read_stable {xs : Bytes} (enough : 16 ≤ xs.length) (ys : Bytes) :
    readPair (xs ++ ys) = readPair xs := by
  rw [readPair,readPair,List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop];omega)]

theorem split_packet (s : State) {a : Bytes} (size : a.length = 16) (b : Bytes) :
    absorb s (a ++ b) =
      combine (lower s.left (readPair a)) (lower s.right (readPair b)) := by
  have drop : (a ++ b).drop 16 = b := size ▸ List.drop_left
  rw [absorb,packet,independent,read_stable (Nat.le_of_eq size.symm),drop]

def foldPairs (s : State) : List (Bytes × Bytes) → State
  | [] => s
  | (a,b)::rest => foldPairs (absorb s (a ++ b)) rest

def halfFold (s : Half) (inputs : List Bytes) :=
  inputs.foldl (fun state xs => lower state (readPair xs)) s

theorem transpose (s : State) (items : List (Bytes × Bytes))
    (formed : ∀ p ∈ items, p.1.length = 16 ∧ p.2.length = 16) :
    foldPairs s items = combine (halfFold s.left (items.map Prod.fst))
      (halfFold s.right (items.map Prod.snd)) := by
  induction items generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    rw [foldPairs,split_packet s (formed (a,b) (by simp)).1,
      ih _ (fun p mem => formed p (List.mem_cons_of_mem _ mem))]
    rfl

end RCompress.Highway
