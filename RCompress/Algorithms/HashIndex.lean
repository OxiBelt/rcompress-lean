import RCompress.Algorithms.LCP

namespace RCompress.LZ.HashIndex

/-- Three-byte bucket key. Every candidate must still pass the byte
    comparator, including when slots is one. -/
def hash (slots : Nat) (a : Buffer) (i : Nat) :=
  let x := (a[i]?.getD 0).toNat + 256*(a[i+1]?.getD 0).toNat +
    65536*(a[i+2]?.getD 0).toNat
  (x*0x1e35a7bd/65536 + x) % max 1 slots

theorem bound (slots : Nat) (a : Buffer) (i : Nat) :
    hash slots a i < max 1 slots := Nat.mod_lt _ (by omega)

theorem same {a : Buffer} {i j n : Nat} (agree : Agrees a i j n) (enough : 3 ≤ n)
    (slots : Nat) : hash slots a i = hash slots a j := by
  simp only [hash,show a[i]? = a[j]? from agree 0 (by omega),agree 1 (by omega),agree 2 (by omega)]

/-- List-based specification of the bucket at position i. -/
def earlier (key : Nat → Nat) (bucket i : Nat) :=
  (List.range i).reverse.filter fun j => key j == bucket

theorem earlier_iff {key : Nat → Nat} {bucket i j : Nat} :
    j ∈ earlier key bucket i ↔ j < i ∧ key j = bucket := by
  simp [earlier]

theorem earlier_order (key : Nat → Nat) (bucket i : Nat) :
    (earlier key bucket i).Pairwise (· > ·) := by
  apply List.Pairwise.filter
  rw [List.pairwise_reverse]
  exact List.pairwise_lt_range

theorem earlier_step (key : Nat → Nat) (bucket i : Nat) :
    earlier key bucket (i+1) =
    if key i = bucket then i :: earlier key bucket i else earlier key bucket i := by
  simp [earlier,List.range_succ,List.filter_cons]

/-- Each head is a shared immutable tail. Store the previous head at
    each position. No per-position list copy or full table snapshot. -/
structure Build where
  heads : Array (List Nat)
  links : Array (List Nat)
  deriving Repr, Inhabited

def begin (count : Nat) : Build := ⟨Array.replicate count [],#[]⟩

def push (t : Build) (i b : Nat) : Build :=
  let older := t.heads[b]?.getD []
  ⟨t.heads.setIfInBounds b (i::older),t.links.push older⟩

def fill (key : Nat → Nat) (t : Build) (i : Nat) : Nat → Build
  | 0 => t
  | n+1 => fill key (push t i (key i)) (i+1) n

def Correct (key : Nat → Nat) (count i : Nat) (t : Build) :=
  t.heads.size = count ∧ t.links.size = i ∧
  (∀ b < count, t.heads[b]? = some (earlier key b i)) ∧
  (∀ j < i, t.links[j]? = some (earlier key (key j) j))

variable {key : Nat → Nat} {slots cnt i : Nat} {t : Build} {a : Buffer}

theorem initial (key : Nat → Nat) (count : Nat) : Correct key count 0 (begin count) := by
  simp [Correct,begin,earlier]
  intro b lt
  simp [lt]

theorem Correct.add (valid : Correct key cnt i t) (range : key i < cnt) :
    Correct key cnt (i+1) (push t i (key i)) := by
  obtain ⟨heads,links,all,rows⟩ := valid
  have older := all _ range
  refine ⟨by simp [push,heads],by simp [push,links],?_,?_⟩
  · intro b lt
    simp only [push,Array.getElem?_setIfInBounds,heads,range,↓reduceIte,older,Option.getD_some]
    by_cases eq : key i = b
    · subst b;simp [earlier_step]
    · simp [eq,all _ lt,earlier_step]
  · intro j lt
    simp only [push,Array.getElem?_push,links,older,Option.getD_some]
    split
    next eq => subst j;rfl
    next ne => exact rows _ (by omega)

theorem Correct.filled (valid : Correct key cnt i t) (size : ∀ j, key j < cnt) (n : Nat) :
    Correct key cnt (i+n) (fill key t i n) := by
  induction n generalizing i t with
  | zero => exact valid
  | succ n ih =>
    rw [fill,show i+(n+1) = i+1+n by omega]
    exact ih (valid.add (size i))

abbrev Index := Array (List Nat)

def build (slots : Nat) (a : Buffer) : Index :=
  (fill (hash slots a) (begin (max 1 slots)) 0 a.size).links

def row (index : Index) (i : Nat) := index[i]?.getD []

theorem correct (slots : Nat) (a : Buffer) :
    (build slots a).size = a.size ∧
    ∀ i < a.size, row (build slots a) i = earlier (hash slots a) (hash slots a i) i := by
  have table := (initial (hash slots a) (max 1 slots)).filled (bound slots a) a.size
  rw [Nat.zero_add] at table
  exact ⟨table.2.1,fun i lt => by simp [row,build,table.2.2.2 _ lt]⟩

theorem row_iff {i j : Nat} (valid : i < a.size) :
    j ∈ row (build slots a) i ↔ j < i ∧ hash slots a j = hash slots a i := by
  rw [(correct slots a).2 i valid,earlier_iff]

theorem row_order (slots : Nat) (a : Buffer) (i : Nat) :
    (row (build slots a) i).Pairwise (· > ·) := by
  by_cases inRange : i < a.size
  · rw [(correct slots a).2 i inRange]
    exact earlier_order ..
  · simp [row,Array.getElem?_eq_none (by rw [(correct slots a).1];omega : (build slots a).size ≤ i)]

theorem present {p : Limits} {d n : Nat} (long : 3 ≤ p.minLength)
    (ok : Edge p a i (.copy d n)) (slots : Nat) :
    i-d ∈ row (build slots a) i := by
  obtain ⟨range,positive,history,fit,eq⟩ := edge_copy.mp ok
  have := range.2.2.1
  exact (row_iff (by omega : i < a.size)).mpr
    ⟨by omega,(same eq (by omega) slots).symm⟩

end RCompress.LZ.HashIndex
