import RCompress.Prefix.Book

/-! A prefix lookup stores a consumed length and residual subtree.
    Short lookahead falls back to the original tree. No zero extension
    and no implicit reads past the caller's suffix are required. -/
namespace RCompress.PrefixCode
open Wire

structure Jump where
  consumed : Nat
  resume : Tree
  deriving Inhabited

def descend (t : Tree) : Bits → Jump
  | [] => ⟨0,t⟩
  | b :: bs =>
    match t with
    | .node l r =>
      let j := descend (if b then r else l) bs
      ⟨1+j.consumed,j.resume⟩
    | _ => ⟨0,t⟩

theorem descend_le (t : Tree) (bs : Bits) : (descend t bs).consumed ≤ bs.length := by
  induction bs generalizing t with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    cases t with
    | node l r =>
      simp only [descend,List.length_cons]
      have := ih (if b then r else l)
      omega
    | _ => exact Nat.zero_le _

theorem descend_read (t : Tree) (front tail : Bits) :
    let j := descend t front
    j.resume.read ((front ++ tail).drop j.consumed) = t.read (front ++ tail) := by
  induction front generalizing t with
  | nil => simp [descend]
  | cons b bs ih =>
    cases t with
    | node l r =>
      simp only [descend,List.cons_append,Nat.add_comm 1, List.drop_succ_cons, Tree.read]
      exact ih _
    | _ => rfl

def table (t : Tree) (k : Nat) : Array Jump :=
  ((List.range (2^k)).map fun i => descend t (low k i)).toArray

theorem table_size (t : Tree) (k : Nat) : (table t k).size = 2^k := by simp [table]

theorem table_index (t : Tree) (bits : Bits) :
    (table t bits.length)[value bits]? = some (descend t bits) := by
  rw [table,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (value_bound bits)]
  simp [low_value]

def dispatch (t : Tree) (k : Nat) (lut : Array Jump) (bs : Bits) : Option (Nat × Bits) :=
  let a := bs.take k
  if a.length = k then
    let j := lut[value a]?.getD ⟨0,t⟩
    j.resume.read (bs.drop j.consumed)
  else t.read bs

theorem dispatch_eq (t : Tree) (k : Nat) (bs : Bits) :
    dispatch t k (table t k) bs = t.read bs := by
  simp only [dispatch]
  split
  next len =>
    have get := table_index t (bs.take k)
    rw [len] at get
    rw [get,Option.getD_some]
    have e := descend_read t (bs.take k) (bs.drop k)
    simpa only [List.take_append_drop] using e
  next => rfl

/-- A layout can specialize a hot subtree without allocating an
    exponential table over the entire alphabet. One jump per path. -/
inductive Plan where
  | scalar
  | jump (lookahead : Nat)
  | fork (left right : Plan)
  deriving Repr, Inhabited

def compile (t : Tree) : Plan → Reader Nat
  | .scalar => t.read
  | .jump k => dispatch t k (table t k)
  | .fork lp rp =>
    match t with
    | .node l r =>
      let left := compile l lp
      let right := compile r rp
      fun bs => match bs with
        | [] => none
        | b :: rest => (if b then right else left) rest
    | _ => t.read

theorem compile_equiv (t : Tree) (p : Plan) : compile t p = t.read := by
  induction p generalizing t with
  | scalar => rw [compile]
  | jump k => rw [compile]; exact funext (dispatch_eq t k)
  | fork lp rp ihl ihr =>
    cases t with
    | node l r =>
      rw [compile,ihl,ihr]
      funext bs
      cases bs with
      | nil => rfl
      | cons b rest => cases b <;> rfl
    | _ => rfl

def planned (o : Order) (ws : List Nat) {depth : Nat} (ok : Fits ws depth)
    (p : Plan) : Alphabet :=
  { book o ws ok with
    parse := compile (Tree.compile (entries o ws)) p
    reading := by rw [compile_equiv]; exact canonical_exact ok o }

end RCompress.PrefixCode
