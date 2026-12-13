import RCompress.Algorithms.HeaderPiece

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic

structure Batch where
  value : Nat
  more : Nat
  deriving Repr, DecidableEq, BEq

def Batch.size (b : Batch) := b.more+1
def Batch.expand (b : Batch) := List.replicate b.size b.value

def batches : List Nat → List Batch
  | [] => []
  | w :: xs =>
    let k := span w xs
    ⟨w,k⟩ :: batches (xs.drop k)
termination_by xs => xs.length
decreasing_by simp;omega

theorem after (w : Nat) (xs : List Nat) :
    xs = List.replicate (span w xs) w ++ xs.drop (span w xs) ∧
    (xs.drop (span w xs)).head? ≠ some w := by
  induction xs with
  | nil => simp [span]
  | cons v xs ih =>
    rw [span]
    split
    next eq => subst v;simpa [List.replicate_succ] using ih
    next diff => simp [Ne.symm diff]

theorem decode_batches (xs : List Nat) : (batches xs).flatMap Batch.expand = xs := by
  rw [batches.eq_def]
  split
  · rfl
  next w ys =>
    rw [List.flatMap_cons,decode_batches (ys.drop (span w ys))]
    simp only [Batch.expand,Batch.size,List.replicate_succ,List.cons_append]
    exact congrArg (w::·) (after w ys).1.symm
termination_by xs.length
decreasing_by subst_vars;simp;omega

def Quote.append (a b : Quote) : Quote := ⟨a.price + b.price, a.commands ++ b.commands⟩

def glue (a b : Option Quote) : Option Quote := do return (← a).append (← b)

def one (p : Prices) (b : Batch) := piece p none b.value b.size

def many (p : Prices) : List Batch → Option Quote
  | [] => some zero
  | b :: bs => glue (one p b) (many p bs)

def solve (p : Prices) (xs : List Nat) := many p (batches xs)

variable {w n : Nat} {p : Prices} {prev : Option Nat} {xs : List Nat}
  {a b : Option Quote}

theorem paste (closed : xs.head? ≠ some w) (pos : 0 < n)
    (first : Best p prev (List.replicate n w) a) (rest : Best p (some w) xs b) :
    Best p prev (List.replicate n w ++ xs) (glue a b) := by
  constructor
  · intro q done
    obtain ⟨v,hv,other⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨z,hz,eq⟩ := Option.bind_eq_some_iff.mp other
    cases eq
    obtain ⟨left,ll⟩ := first.sound v hv
    obtain ⟨right,rr⟩ := rest.sound z hz
    refine ⟨left.append ?_,?_⟩
    · rw [List.getLast?_replicate,ite_eq_right (Nat.ne_of_gt pos)]
      exact right
    · simp [Quote.append,ll,rr]
  · intro rs valid
    obtain ⟨left,right,rfl,head,tail⟩ := valid.split pos closed
    obtain ⟨x,hx,le⟩ := first.cover left head
    obtain ⟨y,hy,ge⟩ := rest.cover right tail
    exact ⟨x.append y,by simp [glue,hx,hy],by simp only [Quote.append,cost_append];omega⟩

theorem different {xs : List Nat} {prev next : Option Nat} {a : Option Quote}
    (original : ∀ w, xs.head? = some w → prev ≠ some w)
    (toNext : ∀ w, xs.head? = some w → next ≠ some w)
    (ok : Best p prev xs a) : Best p next xs a := by
  cases xs with
  | nil =>
    have empty (r : Option Nat) (s : Option Nat) (rs : List Run) (v : Plan p r [] rs) :
        Plan p s [] rs := by rw [v.nil];exact .empty _
    exact ⟨fun _ hit => ⟨empty _ _ _ (ok.sound _ hit).1,(ok.sound _ hit).2⟩,
      fun rs plan => ok.cover rs (empty _ _ _ plan)⟩
  | cons v vs =>
    exact ⟨fun _ hit => ⟨(ok.sound _ hit).1.changed (original _ rfl),(ok.sound _ hit).2⟩,
      fun rs plan => ok.cover rs (plan.changed (toNext _ rfl))⟩

theorem optimal (p : Prices) (xs : List Nat) : Best p none xs (solve p xs) := by
  cases xs with
  | nil => rw [solve,batches,many];exact empty_best
  | cons w ws =>
    have closed : ∀ x, (ws.drop (span w ws)).head? = some x → some w ≠ some x := by
      intro x eq hit
      exact (after w ws).2 (eq.trans hit.symm)
    have next := different (fun _ _ => by simp) closed (optimal p (ws.drop (span w ws)))
    have result := paste (after w ws).2 (Nat.zero_lt_succ (span w ws))
      (piece_best p none w _) next
    rw [List.replicate_succ,List.cons_append,← (after w ws).1] at result
    rw [solve,batches,many]
    exact result
termination_by xs.length
decreasing_by simp;omega

end RCompress.Deflate.Describe
