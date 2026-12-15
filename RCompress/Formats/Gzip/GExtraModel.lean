import RCompress.Formats.Deflate.TrainedFrames

namespace RCompress.Gzip.Subfields
open Wire

/-- A sequence covers its whole byte region. The parsed value
    preserves the order and multiplicity of identifiers. -/
inductive Sequence : List Subfield → Bytes → Prop where
  | nil : Sequence [] []
  | more {x : Subfield} {len data : Bytes} {xs : List Subfield} :
      x.second ≠ 0 → LEField 2 x.data.length len → Sequence xs data →
      Sequence (x::xs) (x.first::x.second::(len++x.data++data))

def bytes (xs : List Subfield) := xs.flatMap Subfield.bytes

def legal (xs : List Subfield) := ∀ x ∈ xs, x.Valid

variable {xs ys : List Subfield} {data : Bytes} {x : Subfield}

theorem bytes_cons (x : Subfield) (xs : List Subfield) :
    bytes (x::xs) = x.bytes++bytes xs := rfl

theorem spelling : Sequence xs data ↔ legal xs ∧ data = bytes xs := by
  constructor
  · intro ok
    induction ok with
    | nil => exact ⟨by simp [legal],rfl⟩
    | more id len _ ih =>
      obtain ⟨fit,rfl⟩ := leField_iff.mp len
      obtain ⟨good,rfl⟩ := ih
      exact ⟨List.forall_mem_cons.mpr ⟨⟨id,fit⟩,good⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨⟨id,fit⟩,good⟩ := List.forall_mem_cons.mp ok
      exact .more id (leField_iff.mpr ⟨fit,rfl⟩) (ih good)

theorem size (x : Subfield) : x.bytes.length = 4+x.data.length := by
  simp [Subfield.bytes];omega

theorem nonempty (x : Subfield) (tail : Bytes) : x.bytes++tail ≠ [] :=
  List.ne_nil_of_length_pos (by rw [List.length_append,size];omega)

theorem decrease {tail : Bytes} (hit : readSubfield data = some (x,tail)) :
    tail.length+4 ≤ data.length := by
  rw [(subfield_iff.mp hit).2,List.length_append,size]
  omega

def loop (rev : List Subfield) (data : Bytes) : Option (List Subfield) :=
  if data = [] then some rev.reverse
  else
    match _hit : readSubfield data with
    | none => none
    | some (x,tail) => loop (x::rev) tail
termination_by data.length
decreasing_by have := decrease _hit;omega

theorem sound (rev : List Subfield) (data : Bytes)
    (got : loop rev data = some ys) :
    ∃ xs, Sequence xs data ∧ ys = rev.reverse++xs := by
  rw [loop] at got
  split at got
  next eq => subst data;cases got;exact ⟨[],.nil,by simp⟩
  next _ =>
    split at got
    next => contradiction
    next x tail hit =>
      obtain ⟨xs,proof,rfl⟩ := sound (x::rev) tail got
      obtain ⟨⟨id,fit⟩,rfl⟩ := subfield_iff.mp hit
      exact ⟨x::xs,.more id (leField_iff.mpr ⟨fit,rfl⟩) proof,by simp⟩
termination_by data.length
decreasing_by have := decrease (by assumption);omega

theorem complete (ok : Sequence xs data) (rev : List Subfield) :
    loop rev data = some (rev.reverse++xs) := by
  obtain ⟨good,rfl⟩ := spelling.mp ok
  clear ok
  induction xs generalizing rev with
  | nil => rw [loop];simp [bytes]
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp good
    have hit := (subfield_iff (xs := x.bytes++bytes xs) (rest := bytes xs)).mpr ⟨valid,rfl⟩
    rw [bytes_cons,loop,ite_eq_right (nonempty x (bytes xs)),hit]
    simp [ih _ rest]

def parse := loop []

theorem exact : parse data = some xs ↔ Sequence xs data := by
  constructor
  · intro got
    obtain ⟨ws,good,rfl⟩ := sound [] data got
    exact good
  · intro ok;exact complete ok []

theorem unique (a : Sequence xs data) (b : Sequence ys data) : xs = ys :=
  Option.some.inj ((exact.mpr a).symm.trans (exact.mpr b))

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields
open Wire

/-- A structured interpretation of the XLEN region. -/
inductive Region : List Subfield → Bytes → Prop where
  | present {xs payload field} : LEField 2 payload.length field → Sequence xs payload →
      Region xs (field++payload)

def valid (xs : List Subfield) := legal xs ∧ (bytes xs).length < 65536

def emit (xs : List Subfield) := extraBytes true (bytes xs)

variable {xs : List Subfield} {data front rest : Bytes}

theorem region : Region xs front ↔ valid xs ∧ front = emit xs := by
  constructor
  · intro ok
    cases ok with
    | present size items =>
      obtain ⟨good,rfl⟩ := spelling.mp items
      obtain ⟨cap,rfl⟩ := leField_iff.mp size
      exact ⟨⟨good,cap⟩,rfl⟩
  · rintro ⟨⟨good,cap⟩,rfl⟩
    exact .present (leField_iff.mpr ⟨cap,rfl⟩) (spelling.mpr ⟨good,rfl⟩)

def read : ByteReader (List Subfield) := fun data => do
  let (raw,tail) ← readExtra true data
  let xs ← parse raw
  return (xs,tail)

theorem read_iff :
    read data = some (xs,rest) ↔ ∃ front, Region xs front ∧ data = front++rest := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,extra_iff,exact,
    spelling,Option.pure_def,Option.some.injEq,Prod.mk.injEq,region]
  constructor
  · rintro ⟨_,_,⟨fit,rfl⟩,_,⟨ok,rfl⟩,rfl,rfl⟩
    exact ⟨_,⟨⟨ok,fit⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨⟨ok,fit⟩,rfl⟩,rfl⟩
    exact ⟨_,_,⟨fit,rfl⟩,_,⟨ok,rfl⟩,rfl,rfl⟩

theorem roundtrip (ok : valid xs) (ys : Bytes) :
    read (emit xs++ys) = some (xs,ys) :=
  read_iff.mpr ⟨_,region.mpr ⟨ok,rfl⟩,rfl⟩

theorem asOpaque (ok : read data = some (xs,rest)) : readExtra true data = some (bytes xs,rest) := by
  obtain ⟨_,good,rfl⟩ := read_iff.mp ok
  obtain ⟨⟨_,fit⟩,rfl⟩ := region.mp good
  exact extra_iff.mpr ⟨fit,rfl⟩

theorem boundary :
    readExtra true [3,0,65,112,0,0] = some ([65,112,0],[0]) ∧
    read [3,0,65,112,0,0] = none ∧
    read [4,0,65,112,0,0] = some ([⟨65,112,[]⟩],[]) := by decide +kernel

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields

def mass (xs : List Subfield) := (xs.map fun x => x.data.length).sum

theorem account (xs : List Subfield) :
    (bytes xs).length = 4*xs.length+mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [bytes_cons,List.length_append,size,ih,List.length_cons]
    have add : mass (x::xs) = x.data.length+mass xs := by simp [mass]
    rw [add];omega

theorem bounds {xs : List Subfield} (ok : valid xs) :
    xs.length ≤ 16383 ∧ mass xs ≤ 65531 := by
  have := ok.2
  rw [account] at this
  cases xs with
  | nil => decide
  | cons => rw [List.length_cons] at this ⊢;omega

def padding (n : Nat) : Subfield := ⟨65,112,List.replicate n 0⟩

def exampleOf (more data : Nat) := padding data::List.replicate more (padding 0)

theorem padding_ok {n : Nat} (small : n < 65536) : (padding n).Valid := by
  simp [Subfield.Valid,padding,small]

theorem realizes {more data : Nat} (ok : 4*(more+1)+data < 65536) :
    valid (exampleOf more data) ∧ (exampleOf more data).length = more+1 ∧
    mass (exampleOf more data) = data := by
  have count : (exampleOf more data).length = more+1 := by simp [exampleOf]
  have sum : mass (exampleOf more data) = data := by
    simp [exampleOf,mass,padding]
  refine ⟨⟨?_,by rw [account,count,sum];exact ok⟩,count,sum⟩
  intro f mem
  rcases List.mem_cons.mp mem with rfl|r
  · exact padding_ok (by omega)
  · rw [(List.mem_replicate.mp r).2]
    exact padding_ok (by decide)

theorem feasible {n d : Nat} :
    (∃ xs, valid xs ∧ xs.length = n ∧ mass xs = d) ↔
      n = 0 ∧ d = 0 ∨ 0 < n ∧ 4*n+d < 65536 := by
  constructor
  · rintro ⟨xs,⟨_,size⟩,rfl,rfl⟩
    rw [account] at size
    cases xs with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons => exact Or.inr ⟨Nat.zero_lt_succ _,size⟩
  · rintro (⟨rfl,rfl⟩|⟨pos,cap⟩)
    · exact ⟨[],⟨by simp [legal],by decide⟩,rfl,rfl⟩
    · cases n with
      | zero => contradiction
      | succ m => exact ⟨_,realizes cap⟩

theorem sharp : (∃ xs, valid xs ∧ xs.length = 16383 ∧ mass xs = 3) ∧
    (∃ xs, valid xs ∧ xs.length = 1 ∧ mass xs = 65531) :=
  ⟨feasible.mpr (by decide),feasible.mpr (by decide)⟩

end RCompress.Gzip.Subfields

namespace RCompress.Gzip.Subfields

/-- Charge one attempt at the start of every subfield,
    including a failed final attempt if there are bytes left. -/
def attempts (bs : Bytes) : Nat :=
  if bs = [] then 0 else
    match _hit : readSubfield bs with
    | none => 1
    | some (_,tail) => attempts tail + 1
termination_by bs.length
decreasing_by have := decrease _hit;omega

theorem upper (bs : Bytes) : 4*attempts bs ≤ bs.length+3 := by
  rw [attempts]
  split
  next => omega
  next ne =>
    split
    next => have := List.length_pos_iff.mpr ne;omega
    next f tail hit =>
      have := upper tail
      have := decrease hit
      omega
termination_by bs.length
decreasing_by have := decrease (by assumption);omega

theorem prepend {xs : List Subfield} (ok : legal xs) (bs : Bytes) :
    attempts (bytes xs++bs) = xs.length+attempts bs := by
  induction xs with
  | nil => simp [bytes]
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp ok
    have hit := (subfield_iff (xs := x.bytes++(bytes xs++bs)) (rest := bytes xs++bs)).mpr ⟨valid,rfl⟩
    rw [bytes_cons,List.append_assoc,attempts,ite_eq_right (nonempty x _),hit]
    dsimp only
    rw [ih rest,List.length_cons]
    omega

theorem cost {xs : List Subfield} {bs : Bytes} (ok : Sequence xs bs) :
    attempts bs = xs.length := by
  obtain ⟨good,rfl⟩ := spelling.mp ok
  have z : attempts [] = 0 := by rw [attempts];rfl
  simpa [z] using prepend good []

theorem max_tries :
    (∀ bs : Bytes, bs.length < 65536 → attempts bs ≤ 16384) ∧
    ∃ bs : Bytes, bs.length = 65535 ∧ attempts bs = 16384 ∧ parse bs = none := by
  constructor
  · intro bs lt;have := upper bs;omega
  · let xs := exampleOf 16382 0
    obtain ⟨⟨ok,_⟩,len,sum⟩ := realizes (more := 16382) (data := 0) (by decide)
    let bs := bytes xs++[65,112,0]
    have length : bs.length = 65535 := by
      rw [show bs = bytes (exampleOf 16382 0)++[65,112,0] by rfl,List.length_append,account,len,sum]
      rfl
    have count : attempts bs = 16384 := by
      have tail : attempts [65,112,0] = 1 := by decide +kernel
      rw [show bs = bytes (exampleOf 16382 0)++[65,112,0] by rfl,prepend ok,len,tail]
    refine ⟨bs,length,count,?_⟩
    cases h : parse bs with
    | none => rfl
    | some fs =>
      have good := exact.mp h
      have size := cost good
      have eq := congrArg List.length (spelling.mp good).2
      rw [account] at eq
      omega

end RCompress.Gzip.Subfields
