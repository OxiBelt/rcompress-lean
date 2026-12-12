import RCompress.Algorithms.Match
import RCompress.Algorithms.Indexed

/-!
Coordinate version of LZ parsing. The buffer contains any preset prefix
and the entire uncompressed input. Positions count bytes from the
beginning of this buffer, so a preset dictionary only changes the
initial position. No token can refer to data before position zero.
-/
namespace RCompress.LZ

def before (a : Buffer) (i : Nat) := a.toList.take i
def remaining (a : Buffer) (i : Nat) := a.toList.drop i

def Edge (p : Limits) (a : Buffer) (i : Nat) (t : Token) :=
  Step p (before a i) t ((remaining a i).take t.size)

def Parse (p : Limits) (a : Buffer) (i : Nat) (ts : List Token) :=
  Expands p (before a i) ts (remaining a i)

variable {a : Buffer} {i j d n : Nat} {p : Limits} {t : Token} {ts : List Token}

@[simp] theorem before_length (a : Buffer) (i : Nat) : (before a i).length = min i a.size := by
  simp [before]

@[simp] theorem remaining_length (a : Buffer) (i : Nat) :
    (remaining a i).length = a.size-i := by simp [remaining]

theorem Edge.move (edge : Edge p a i t) : 0 < t.size ∧ i+t.size ≤ a.size := by
  have pos := Step.positive edge
  have len := Step.size edge
  rw [List.length_take,remaining_length] at len pos
  omega

theorem parse_cons : Parse p a i (t::ts) ↔ Edge p a i t ∧ Parse p a (i+t.size) ts := by
  rw [Parse,expands_split]
  simp only [Edge,before,remaining,Parse,List.take_add,List.drop_drop]

theorem parse_nil : Parse p a i [] ↔ a.size ≤ i := by
  rw [Parse,expands_nil,List.eq_nil_iff_length_eq_zero,remaining_length]
  omega

theorem parse_initial (p : Limits) (h xs : Bytes) (ts : List Token) :
    Parse p (h ++ xs).toArray h.length ts ↔ Expands p h ts xs := by
  simp [Parse,before,remaining]

theorem literal {b : UInt8} : Edge p a i (.lit b) ↔ a[i]? = some b := by
  change (a.toList.drop i).take 1 = [b] ↔ _
  rw [List.take_one,List.head?_drop,Array.getElem?_toList]
  cases a[i]? <;> simp

/-- Indexed byte equations. Bounds in the copy theorem below ensure
    both operands exist, even when d is smaller than n. -/
def Agrees (a : Buffer) (i j n : Nat) := ∀ u < n, a[i+u]? = a[j+u]?

theorem agree_take : Agrees a i j n ↔
    (remaining a i).take n = (remaining a j).take n := by
  constructor
  · intro ok
    apply List.ext_getElem?
    intro k
    simp only [remaining,List.getElem?_take,List.getElem?_drop,Array.getElem?_toList]
    split
    next lt => exact ok _ lt
    next => rfl
  · intro eq u lt
    have h := congrArg (fun (xs : Bytes) => xs[u]?) eq
    simpa only [remaining,List.getElem?_take_of_lt lt,List.getElem?_drop,
      Array.getElem?_toList] using h

theorem edge_copy : Edge p a i (.copy d n) ↔
    Range p d n ∧ 0 < d ∧ d ≤ i ∧ i+n ≤ a.size ∧ Agrees a i (i-d) n := by
  change Step p (before a i) (.copy d n) ((remaining a i).take n) ↔ _
  rw [← matchTest_iff]
  simp only [matchTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.length_drop,
    slice,agree_take,before,remaining,List.take_append_drop,List.length_take,
    Array.length_toList]
  constructor
  · rintro ⟨⟨legal,positive,history,fit⟩,eq⟩
    have := legal.2.1
    rw [Nat.min_eq_left (by omega : i ≤ a.size)] at eq
    exact ⟨legal,positive,by omega,by omega,eq⟩
  · rintro ⟨legal,positive,history,fit,eq⟩
    rw [Nat.min_eq_left (by omega : i ≤ a.size)]
    exact ⟨⟨legal,positive,history,by omega⟩,eq⟩

theorem Agrees.prefix (ok : Agrees a i j n) {m : Nat} (short : m ≤ n) : Agrees a i j m :=
  fun _ lt => ok _ (Nat.lt_of_lt_of_le lt short)

theorem Agrees.next : Agrees a i j (n+1) ↔
    a[i]? = a[j]? ∧ Agrees a (i+1) (j+1) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro u lt
    rw [show i+1+u = i+(u+1) by omega,show j+1+u = j+(u+1) by omega]
    exact h _ (by omega)
  · rintro ⟨eq,h⟩ (_|u) lt
    · exact eq
    · rw [show i+(u+1) = i+1+u by omega,show j+(u+1) = j+1+u by omega]
      exact h _ (by omega)

end RCompress.LZ
