import RCompress.Formats.Zstd.Reverse.DeferredLedger
import RCompress.Formats.Zstd.Joint.DeferredLiterals

namespace RCompress.Zstd.Backward.Deferred
open LZ

def next : Token → Pending → Pending × Nat
  | .lit _,xs => (literal xs,0)
  | .copy d _,xs => attach d xs.isEmpty xs

structure Report where
  pending : Pending
  paid : Nat
  visits : Nat
  deriving Repr, Inhabited, DecidableEq

def prepend (t : Token) (s : Report) : Report :=
  let z := next t s.pending
  ⟨z.1,z.2+s.paid,s.pending.length+s.visits⟩

def report (ts : List Token) := ts.foldr prepend ⟨[],0,0⟩
def pending (ts : List Token) := (report ts).pending

theorem ordered (ts : List Token) : Ordered (pending ts) := by
  induction ts with
  | nil => exact ⟨by simp [pending,report],.nil⟩
  | cons t ts ih =>
    cases t with
    | lit => exact ih.literal
    | copy d _ => exact ih.attach d _

theorem size (ts : List Token) : (pending ts).length ≤ 3 := (ordered ts).bound

theorem empty (ts : List Token) :
    pending ts = [] ↔ Joined.count ts = 0 := by
  induction ts with
  | nil => exact iff_of_true rfl rfl
  | cons t ts ih =>
    change (next t (pending ts)).1 = [] ↔ _
    cases t with
    | lit => simpa [next,literal,Joined.count] using ih
    | copy => simp [next,attach,Joined.count]

theorem terminal (ts : List Token) : (pending ts).isEmpty = (Joined.count ts == 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.isEmpty_iff,empty,beq_iff_eq]

theorem effort (ts : List Token) :
    (report ts).visits + (pending ts).length ≤ 3*ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have bound := size (t::ts)
    change (pending ts).length + (report ts).visits + _ ≤ _
    rw [List.length_cons]
    omega

theorem runBound (ts : List Token) : (report ts).visits ≤ 3*(ts.length-1) := by
  cases ts with
  | nil => exact Nat.le_refl _
  | cons t ts =>
    change (pending ts).length + (report ts).visits ≤ _
    have := effort ts
    rw [List.length_cons];omega

end RCompress.Zstd.Backward.Deferred
