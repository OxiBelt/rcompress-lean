import RCompress.Spec.RunSplit

namespace RCompress.Brotli.Run
open Deflate.Describe (span)

structure Piece where
  before : Nat
  value : Nat
  size : Nat
  deriving Inhabited, Repr, DecidableEq, BEq

def pieces (v : Nat) : List Nat → List Piece
  | [] => []
  | w::ws =>
    let k := span w ws
    ⟨v,w,k+1⟩ :: pieces (anchor v w) (ws.drop k)
termination_by ws => ws.length
decreasing_by simp;omega

def spell (p : Prices) : List Piece → Option (List Op)
  | [] => some []
  | b::bs => do
    return (← pick p b.before b.value b.size) ++ (← spell p bs)

structure Solution (p : Prices) (r : Repetition) (ws : List Nat) (out : Option (List Op)) : Prop where
  sound : ∀ ops, out = some ops → Offered p ops ∧ ∃ t, Expands r ops ws t
  cover : ∀ ops t, Offered p ops → Expands r ops ws t →
    ∃ alt, out = some alt ∧ charge p alt ≤ charge p ops

def Starts (r : Repetition) (xs : List Nat) := ∀ w, xs.head? = some w → fresh r w

variable {r s t : Repetition} {v w n : Nat} {p : Prices} {xs : List Nat}
  {bs : List Piece} {as : List Op}

theorem finishStable (mem : 0 < r.nonzero) (closed : xs.head? ≠ some w) (endState : End r.nonzero w t) :
    0 < t.nonzero ∧ Starts t xs := by
  refine ⟨endState.positive mem,?_⟩
  intro y head
  exact endState.change (fun eq => closed (eq ▸ head))

theorem attach (fit : w ≤ 15) (pos : 0 < n) (mem : 0 < r.nonzero)
    (start : fresh r w) (closed : xs.head? ≠ some w)
    (tail : ∀ s, End r.nonzero w s → Solution p s xs (spell p bs)) :
    Solution p r (List.replicate n w ++ xs) (spell p (⟨r.nonzero,w,n⟩::bs)) := by
  constructor
  · intro ops done
    obtain ⟨first,got,next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨more,hit,result⟩ := Option.bind_eq_some_iff.mp next
    cases result
    obtain ⟨enabled,⟨s,reads,last⟩,_⟩ := schedule pos fit start mem got
    obtain ⟨on,t,rest⟩ := (tail s last).sound _ hit
    exact ⟨List.forall_mem_append.mpr ⟨enabled,on⟩,t,reads.append rest⟩
  · intro ops t enabled reads
    obtain ⟨front,back,s,rfl,left,right⟩ := reads.split pos closed
    obtain ⟨on,allowed⟩ := List.forall_mem_append.mp enabled
    obtain ⟨a,one⟩ := exists_of_rival pos start mem on left
    have cheap := (schedule pos fit start mem one).2.2 _ _ on left
    obtain ⟨b,two,more⟩ := (tail s (finishes left pos mem)).cover _ _ allowed right
    have glue (l m : List Op) : charge p (l++m) = charge p l + charge p m :=
      by simp [charge]
    exact ⟨a++b,by simp [spell,one,two],by rw [glue,glue];exact Nat.add_le_add cheap more⟩

theorem solve (p : Prices) (r : Repetition) (xs : List Nat) (mem : 0 < r.nonzero)
    (fit : ∀ i ∈ xs, i ≤ 15) (start : Starts r xs) :
    Solution p r xs (spell p (pieces r.nonzero xs)) := by
  cases xs with
  | nil =>
    rw [pieces,spell]
    constructor
    · intro ops eq;cases eq;exact ⟨by simp [Offered],_,.nil _⟩
    · exact fun _ _ _ _ => ⟨[],rfl,Nat.zero_le _⟩
  | cons w ws =>
    obtain ⟨bound,rest⟩ := List.forall_mem_cons.mp fit
    have split := Deflate.Describe.after w ws
    have next (s : Repetition) (endState : End r.nonzero w s) :
        Solution p s (ws.drop (span w ws)) (spell p (pieces (anchor r.nonzero w) (ws.drop (span w ws)))) := by
      obtain ⟨positive,fresh⟩ := finishStable mem split.2 endState
      rw [← endState.1]
      exact solve _ _ _ positive (fun _ h => rest _ (List.mem_of_mem_drop h)) fresh
    have made := attach bound (Nat.zero_lt_succ (span w ws)) mem (start w rfl) split.2 next
    rw [List.replicate_succ,List.cons_append,← split.1] at made
    rw [pieces]
    exact made
termination_by xs.length
decreasing_by subst_vars;simp;omega

end RCompress.Brotli.Run
