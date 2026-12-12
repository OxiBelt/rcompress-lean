import RCompress.Formats.Deflate.CodeHeader
import RCompress.Formats.Deflate.Body

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode LZ

structure Books where
  literals : List Nat
  distances : List Nat
  left : Fits literals 15
  right : Fits distances 15

def Books.ll (b : Books) := fastBook .shorterFirst b.literals b.left
def Books.dd (b : Books) := fastBook .shorterFirst b.distances b.right

def Accepted (rule : Rule) (ws : List Nat) :=
  rule = .canonical ∨ used ws 15 = 2^15 ∨
  (ws.all (· ≤ 1) = true ∧ ws.count 1 ≤ 1)

instance (rule : Rule) (ws : List Nat) : Decidable (Accepted rule ws) := by
  unfold Accepted
  infer_instance

def Legal (rule : Rule) (ls ds : List Nat) :=
  0 < width ls 256 ∧ Accepted rule ls ∧ Accepted rule ds

instance (rule : Rule) (ls ds : List Nat) : Decidable (Legal rule ls ds) := by
  unfold Legal
  infer_instance

inductive HeaderSpec (rule : Rule) : Books → Bits → Prop where
  | trees {b : Books} {m head bits} :
    MetaSpec rule m head → b.literals.length = m.literals → b.distances.length = m.distances →
    Widths m.alphabet none (b.literals ++ b.distances) bits →
    Legal rule b.literals b.distances → HeaderSpec rule b (head ++ bits)

def make (rule : Rule) (n : Nat) (ws : List Nat) : Option Books :=
  let ls := ws.take n
  let ds := ws.drop n
  if safe : Fits ls 15 ∧ Fits ds 15 then
    if Legal rule ls ds then some ⟨ls,ds,safe.1,safe.2⟩ else none
  else none

def readHeader (rule : Rule) (bs : Bits) : Option (Books × Bits) := do
  let (m,tail) ← readMeta rule bs
  let (ws,rest) ← readWidths m.alphabet none (m.literals + m.distances) tail
  let b ← make rule m.literals ws
  return (b,rest)

variable {rule : Rule} {b : Books} {bs rest : Bits}

theorem make_iff {n d : Nat} {ws : List Nat} (size : ws.length = n+d) :
    make rule n ws = some b ↔
      b.literals.length = n ∧ b.distances.length = d ∧
      ws = b.literals ++ b.distances ∧ Legal rule b.literals b.distances := by
  constructor
  · intro got
    simp only [make] at got
    split at got
    next safe =>
      split at got
      next ok =>
        cases got
        exact ⟨by simp [size],by simp [size],(List.take_append_drop ..).symm,ok⟩
      next => contradiction
    next => contradiction
  · rintro ⟨rfl,rfl,rfl,ok⟩
    simp only [make,List.take_left,List.drop_left,dite_eq_left (And.intro b.left b.right),
      ite_eq_left ok]

theorem header_iff : readHeader rule bs = some (b,rest) ↔
    ∃ front, HeaderSpec rule b front ∧ bs = front ++ rest := by
  constructor
  · intro got
    obtain ⟨⟨m,t⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨ws,r⟩,widths,book⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,made,done⟩ := Option.bind_eq_some_iff.mp book
    cases done
    obtain ⟨_,spec,rfl⟩ := meta_iff.mp head
    obtain ⟨len,_,path,rfl⟩ := widths_iff.mp widths
    obtain ⟨l,d,rfl,ok⟩ := (make_iff len).mp made
    exact ⟨_,.trees spec l d path ok,(List.append_assoc ..).symm⟩
  · rintro ⟨_,spec,rfl⟩
    cases spec with
    | @trees m head bits headSpec l d path ok =>
      have len : (b.literals ++ b.distances).length = m.literals + m.distances :=
        by rw [List.length_append,l,d]
      have parse := (meta_iff (bs := head ++ (bits ++ rest)) (rest := bits ++ rest)).mpr
        ⟨_,headSpec,rfl⟩
      have read := path.read rest
      rw [len] at read
      have done := (make_iff len).mpr ⟨l,d,rfl,ok⟩
      simp only [readHeader,List.append_assoc,parse,Option.bind_eq_bind,
        Option.bind_some,read,done,Option.pure_def]

theorem HeaderSpec.bound (ok : HeaderSpec rule b bs) :
    26 ≤ bs.length ∧ b.literals.length + b.distances.length ≤ 318 := by
  cases ok with
  | trees headSpec l d _ _ =>
    obtain ⟨v,rfl⟩ := meta_encoding.mp headSpec
    unfold Metadata.valid at v
    rw [List.length_append,meta_size,l,d]
    omega

theorem HeaderSpec.width_limit (ok : HeaderSpec rule b bs) :
    b.literals.length + b.distances.length ≤ 138 * (bs.length - 26) := by
  cases ok with
  | trees headSpec _ _ runs _ =>
    have lim := runs.cost_bound
    obtain ⟨v,rfl⟩ := meta_encoding.mp headSpec
    unfold Metadata.valid at v
    rw [List.length_append] at lim
    rw [List.length_append,meta_size]
    omega

end RCompress.Deflate.Dynamic
