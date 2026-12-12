import RCompress.Formats.Brotli.Transforms

namespace RCompress.Brotli

structure WordList where
  depths : List Nat
  data : Array UInt8
  deriving Repr, BEq

def population (depths : List Nat) (n : Nat) :=
  let d := depths[n]?.getD 0
  if d = 0 then 0 else 2^d

def offset (depths : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => offset depths n + n * population depths n

def WordList.Valid (w : WordList) := offset w.depths w.depths.length = w.data.size

theorem offset_mono (ds : List Nat) {i j : Nat} (le : i ≤ j) : offset ds i ≤ offset ds j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases same : i = j+1
    · simp [same]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

def WordList.address (words : WordList) (n i : Nat) := offset words.depths n + n*i

def WordList.fetch (words : WordList) (n i : Nat) : Bytes :=
  let start := words.address n i
  (words.data.extract start (start+n)).toList

theorem WordList.slice (w : WordList) (n i : Nat) :
    w.fetch n i = (w.data.toList.drop (w.address n i)).take n := by
  rw [fetch,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]

theorem WordList.in_bounds {words : WordList} {n i : Nat} (ok : words.Valid)
    (lt : i < population words.depths n) : words.address n i + n ≤ words.data.size := by
  have present : n < words.depths.length := by
    by_cases h : n < words.depths.length
    · exact h
    · simp [population,List.getElem?_eq_none (Nat.le_of_not_gt h)] at lt
  have hi := offset_mono words.depths (show n+1 ≤ words.depths.length from present)
  have li := Nat.mul_le_mul_left n (show i+1 ≤ population words.depths n from lt)
  rw [Nat.mul_succ] at li
  rw [offset] at hi
  unfold Valid at ok
  unfold address
  omega

theorem WordList.length {words : WordList} {n i : Nat} (ok : words.Valid)
    (lt : i < population words.depths n) : (words.fetch n i).length = n := by
  have := WordList.in_bounds ok lt
  rw [WordList.slice,List.length_take,List.length_drop]
  simp only [Array.length_toList]
  omega

structure Dictionary where
  words : WordList
  transforms : Array Transform
  deriving Repr, BEq

namespace Dictionary

def capacity (d : Dictionary) (n : Nat) := population d.words.depths n * d.transforms.size

/-- A compressed word ID is a mixed-radix pair: a base-word index
    and a transformation index. The declarative lookup uses list slices. -/
inductive Ref (d : Dictionary) (n : Nat) : Nat → Bytes → Prop where
  | word {index rank t} : index < population d.words.depths n → d.transforms[rank]? = some t →
      Ref d n (index + population d.words.depths n * rank)
        (t.run ((d.words.data.toList.drop (d.words.address n index)).take n))

def get (d : Dictionary) (n id : Nat) : Option Bytes := do
  let count := population d.words.depths n
  if count = 0 then none else
    let t ← d.transforms[id/count]?
    return t.run (d.words.fetch n (id%count))

variable {d : Dictionary} {n id : Nat} {out : Bytes}

theorem get_iff : d.get n id = some out ↔ d.Ref n id out := by
  constructor
  · intro e
    simp only [get] at e
    split at e
    next => contradiction
    next nonzero =>
      obtain ⟨t,op,done⟩ := Option.bind_eq_some_iff.mp e
      cases done
      have ref := Ref.word (Nat.mod_lt id (Nat.pos_of_ne_zero nonzero)) op
      rw [Nat.mod_add_div] at ref
      rwa [WordList.slice]
  · intro spec
    cases spec with
    | @word i rank t lt op =>
      have pos : 0 < population d.words.depths n := by omega
      simp [get,Nat.ne_of_gt pos,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,op,WordList.slice]

theorem available : (∃ out, d.Ref n id out) ↔ id < d.capacity n := by
  constructor
  · rintro ⟨_,spec⟩
    cases spec with
    | @word i rank t lt op =>
      have bound := (Array.getElem?_eq_some_iff.mp op).choose
      have := Nat.mul_le_mul_left (population d.words.depths n)
        (show rank+1 ≤ d.transforms.size from bound)
      rw [Nat.mul_succ] at this
      unfold capacity
      omega
  · intro lt
    unfold capacity at lt
    have pos : 0 < population d.words.depths n := by
      by_cases z : population d.words.depths n = 0
      · simp [z] at lt
      · omega
    rw [Nat.mul_comm] at lt
    have rank := (Nat.div_lt_iff_lt_mul pos).mpr lt
    have spec := Ref.word (d := d) (n := n) (Nat.mod_lt id pos)
      (Array.getElem?_eq_getElem rank)
    rw [Nat.mod_add_div] at spec
    exact ⟨_,spec⟩

theorem result_bound (ok : d.words.Valid) (e : d.get n id = some out) {limit : Nat}
    (budget : ∀ t ∈ d.transforms, t.lead.length + t.trail.length ≤ limit) :
    out.length ≤ n + limit := by
  cases get_iff.mp e with
  | @word i rank t lt op =>
    have cost := budget t (Array.mem_of_getElem? op)
    rw [← WordList.slice]
    have le := t.bound (d.words.fetch n i)
    rw [WordList.length ok lt] at le
    omega

end Dictionary
end RCompress.Brotli
