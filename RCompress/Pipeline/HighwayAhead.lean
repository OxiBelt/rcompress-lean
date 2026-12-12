import RCompress.Algorithms.HighwayHalf

namespace RCompress.Highway

structure Ahead where
  committed : Stream
  pending : Option Half
  deriving Repr, BEq

namespace Ahead

/-- A completed lower half may be reused only once the upper half
    arrives. Keep both the original state and all residual bytes. -/
def stage (s : Stream) : Ahead :=
  ⟨s,if 16 ≤ s.tail.length then some (lower s.state.left (readPair s.tail)) else none⟩

def start (key : Lanes) := stage (Highway.start key)

/-- Count complete two-lane packet transitions. Final padding and
    permutation rounds are common to both schedules. -/
def step (s : Ahead) (b : UInt8) : Ahead × Nat :=
  let xs := s.committed.tail ++ [b]
  let state := s.committed.state
  if xs.length = 32 then
    match s.pending with
    | some left =>
      let right := lower state.right (readPair (xs.drop 16))
      (⟨⟨combine left right,[]⟩,none⟩,1)
    | none => (⟨⟨absorb state xs,[]⟩,none⟩,2)
  else if xs.length = 16 then (⟨⟨state,xs⟩,some (lower state.left (readPair xs))⟩,1)
  else (⟨⟨state,xs⟩,s.pending⟩,0)

def feed (s : Ahead) (xs : Bytes) := xs.foldl (fun w b => (step w b).1) s

def result (s : Ahead) := Highway.result s.committed

def digest (key : Lanes) (xs : Bytes) := result (feed (start key) xs)

variable {s : Stream}

theorem fill {xs : Bytes} (full : xs.length = 32) (state : State) :
    Packets.consume 32 absorb (by decide) state xs = ⟨absorb state xs,[]⟩ := by
  have valid : Packets.Groups 32 absorb state (xs ++ []) ⟨absorb state xs,[]⟩ :=
    .take full (.done (by simp))
  rw [List.append_nil] at valid
  exact valid.result _

theorem single (short : s.tail.length < 32) (b : UInt8) :
    (step (stage s) b).1 = stage (Highway.feed s [b]) ∧
    (step (stage s) b).2 = if s.tail.length = 15 ∨ s.tail.length = 31 then 1 else 0 := by
  let xs := s.tail ++ [b]
  have len : xs.length = s.tail.length+1 := List.length_append
  change _ = stage (Packets.consume 32 absorb _ s.state xs) ∧ _
  by_cases full : xs.length = 32
  · have pending : 16 ≤ s.tail.length := by omega
    have pos : s.tail.length = 15 ∨ s.tail.length = 31 := by omega
    have eq : (s.tail ++ [b]).length = 32 := full
    rw [fill full]
    simp only [stage,step,pending,eq,pos,↓reduceIte,List.length_nil,
      show ¬16 ≤ 0 by decide]
    rw [absorb,packet,independent,show readPair xs = readPair s.tail from read_stable pending _]
    exact ⟨rfl,trivial⟩
  · have frag : Packets.consume 32 absorb (by decide) s.state xs = ⟨s.state,xs⟩ :=
      (Packets.Groups.done (size := 32) (step := absorb) (by omega : xs.length < 32)).result _
    rw [frag]
    have neq : (s.tail ++ [b]).length ≠ 32 := full
    by_cases half : xs.length = 16
    · have eq : (s.tail ++ [b]).length = 16 := half
      simp only [stage,step,eq,half,show s.tail.length = 15 by omega,
        ↓reduceIte,Nat.le_refl,true_or]
      exact ⟨rfl,rfl⟩
    · have ne : (s.tail ++ [b]).length ≠ 16 := half
      have free : ¬(s.tail.length = 15 ∨ s.tail.length = 31) := by omega
      by_cases old : 16 ≤ s.tail.length
      · have more : 16 ≤ xs.length := by omega
        simp only [step,stage,neq,ne,old,more,free,↓reduceIte,
          show readPair xs = readPair s.tail from read_stable old _]
        exact ⟨rfl,trivial⟩
      · have less : ¬16 ≤ xs.length := by omega
        simp only [step,stage,neq,ne,old,less,free,↓reduceIte]
        exact ⟨rfl,trivial⟩

theorem feed_append (s : Ahead) (xs ys : Bytes) :
    feed s (xs ++ ys) = feed (feed s xs) ys := List.foldl_append

theorem refinement (short : s.tail.length < 32) (xs : Bytes) :
    feed (stage s) xs = stage (Highway.feed s xs) := by
  induction xs generalizing s with
  | nil =>
    have h : Packets.Groups 32 absorb s.state s.tail s := .done short
    rw [Highway.feed,Packets.feed,List.append_nil,h.result];rfl
  | cons b bs ih =>
    rw [show b::bs = [b] ++ bs from rfl,feed_append,Highway.feed_append]
    change feed (step (stage s) b).1 _ = _
    rw [(single short b).1]
    exact ih (Nat.lt_succ_of_le (Highway.tail_bound s [b]))

theorem digest_eq (key : Lanes) (xs : Bytes) : digest key xs = Highway.digest key xs := by
  have small : (Highway.start key).tail.length < 32 := by change 0 < 32;decide
  rw [digest,start,refinement small];rfl

end Ahead
end RCompress.Highway
