import RCompress.Algorithms.TapeFront
import RCompress.Cost.ZstdDistinguish

namespace RCompress.Zstd.SplitReplay
open LZ

structure Sources where
  window : Nat
  dict : Buffer
  rule : WindowRule
  deriving Repr

def Sources.ctx (s : Sources) : Context := ⟨s.window,s.dict.toList,s.rule⟩

def Sources.access (s : Sources) (i d : Nat) :=
  (Context.mk s.window [] s.rule).allowed i d

instance (s : Sources) (i d : Nat) : Decidable (s.access i d) := by
  unfold Sources.access
  infer_instance

theorem access_iff (s : Sources) (i d : Nat) : s.access i d ↔ s.ctx.allowed i d := Iff.rfl

def fetch (s : Tape) (dict : Buffer) (written d n : Nat) :=
  if d ≤ written then s.copy d n else s.graft dict written d n

theorem fetch_eq (s : Tape) (dict : Buffer) (written d n : Nat) :
    fetch s dict written d n = s.graft dict written d n := by
  rw [fetch]
  split
  next recent => simp [Tape.graft,Nat.sub_eq_zero_of_le recent]
  next => rfl

/-- Current output extends the ring until the entire block is committed.
    The immutable dictionary stays separate throughout. -/
def loop (src : Sources) (r : Repeats) (s : Tape) (written : Nat)
    (pool : Bytes) (limit : Nat) : List Sequence → Option (Tape × Repeats)
  | [] => if pool.length ≤ limit then some (s.append pool,r) else none
  | q :: qs => do
    let next ← resolve r q.literals q.offset
    let front := pool.take q.literals
    let used := q.literals + q.length
    if sized q ∧ front.length = q.literals ∧
        src.access (written+q.literals) next.first ∧ 0 < next.first ∧
        next.first ≤ src.dict.size + written + front.length ∧ used ≤ limit then
      let data := fetch (s.append front) src.dict (written+q.literals) next.first q.length
      loop src next data (written+used) (pool.drop q.literals) (limit-used) qs
    else none

variable {src : Sources} {s : Tape} {w k d : Nat} {h : Bytes}

def Sufficient (src : Sources) (s : Tape) (written : Nat) :=
  min (src.ctx.reach written) written ≤ s.available

theorem after (small : Sufficient src s h.length) (p : Bytes) :
    Sufficient src (s.append p) (h++p).length := by
  have := src.ctx.monotone (Nat.le_add_right h.length p.length)
  unfold Sufficient Tape.available at *
  rw [List.length_append,Tape.out_size];unfold Tape.append;dsimp only;omega

theorem ready (small : Sufficient src s h.length)
    (allow : src.ctx.allowed h.length d) (fit : d ≤ src.dict.size+h.length) :
    min d h.length ≤ s.available := by
  have le := Context.accessible allow (show d ≤ src.ctx.dictionary.length+h.length by simpa [Sources.ctx])
  unfold Sufficient at small;omega

theorem loop_eq (r : Repeats) (pool : Bytes) (qs : List Sequence)
    (held : s.Holds w h) (small : Sufficient src s h.length) :
    loop src r s h.length pool k qs =
      (execute src.ctx r h pool k qs).map fun z => (s.append z.1,z.2) := by
  induction qs generalizing r pool s h k with
  | nil => rw [loop,execute];split <;> rfl
  | cons q qs ih =>
    rw [loop,execute]
    cases hit : resolve r q.literals q.offset with
    | none => rfl
    | some next =>
      have len : (src.ctx.dictionary ++ h ++ pool.take q.literals).length =
          src.dict.size + h.length + (pool.take q.literals).length := by simp [Sources.ctx,Nat.add_assoc]
      simp only [Option.bind_eq_bind,Option.bind_some,len,← access_iff]
      split
      next guard =>
        obtain ⟨_,count,allowed,pos,space,_⟩ := guard
        let a := pool.take q.literals
        let copy := periodic (src.dict.toList ++ (h++a)) next.first q.length
        have size : a.length = q.literals := count
        have bound : next.first ≤ src.dict.size + (h++a).length := by
          rw [List.length_append,← Nat.add_assoc];exact space
        have avail := ready (after small a)
          (d := next.first) (by rw [List.length_append,size,← access_iff];exact allowed) bound
        have room : next.first ≤ (src.dict.toList ++ (h++a)).length := by simpa using bound
        have body : fetch (s.append a) src.dict (h.length+q.literals) next.first q.length =
            (s.append a).append copy := by
          rw [fetch_eq,show h.length+q.literals = (h++a).length by rw [List.length_append,size],
            Tape.graft_eq _ _ (held.append a) avail bound]
          exact congrArg _ (periodic_eq_scalar pos room).symm
        have advance : (a++copy).length = q.literals+q.length := by simp [size,copy]
        have recEq := ih (k := k-(q.literals+q.length)) next
          (pool.drop q.literals) (held.append (a++copy)) (after small (a++copy))
        rw [show (h++(a++copy)).length = h.length+(q.literals+q.length) by
          rw [List.length_append,advance]] at recEq
        rw [body,Tape.append_append,recEq]
        simp only [Sources.ctx,List.append_assoc]
        cases run : execute ⟨src.window,src.dict.toList,src.rule⟩ next (h ++ (a ++ copy))
          (pool.drop q.literals) (k-(q.literals+q.length)) qs <;>
          simp [a,copy,List.append_assoc,Tape.append_append] at *
      next => rfl

end RCompress.Zstd.SplitReplay
