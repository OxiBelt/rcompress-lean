import RCompress.Formats.Zstd.Chain

namespace RCompress.Zstd.Seq
open Wire FSE

/-- Solve all three predecessor problems given the following state.
    The last sequence can select any matching states. Use successor zero
    as a deterministic tie rule and discard that update. -/
def previous (ts : Tables) (s y : States) : Option (States × Bits) := do
  let (l,bl) ← ts.ll.linear s.ll y.ll
  let (o,bo) ← ts.off.linear s.off y.off
  let (m,bm) ← ts.ml.linear s.ml y.ml
  return (⟨l,o,m⟩,bl ++ bm ++ bo)

def zero : States := ⟨0,0,0⟩

def encodeChain (ts : Tables) : List Sequence → Option (States × Bits)
  | [] => none
  | q :: qs => do
    if sized q ∧ 0 < q.offset then
      if qs = [] then
        let (x,_) ← previous ts (codes q) zero
        return (x,extras q)
      else
        let (y,follow) ← encodeChain ts qs
        let (x,bits) ← previous ts (codes q) y
        return (x,extras q ++ bits ++ follow)
    else none

def encodePayload (ts : Tables) (qs : List Sequence) : Option Bytes := do
  let (x,bs) ← encodeChain ts qs
  return Reverse.finish (initBits ts x ++ bs)

variable {ts : Tables} {s x y : States} {qs : List Sequence} {bs : Bits} {xs : Bytes}

theorem previous_spec (e : previous ts s y = some (x,bs)) :
    Active ts x s ∧ Moves ts x s y bs := by
  obtain ⟨⟨l,a⟩,ll,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨o,b⟩,ofEq,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨m,c⟩,ml,e⟩ := Option.bind_eq_some_iff.mp e
  cases e
  have hl := Table.linear_sound ll
  have ho := Table.linear_sound ofEq
  have hm := Table.linear_sound ml
  refine ⟨?_,⟨a,c,b,hl,hm,ho,rfl⟩⟩
  obtain ⟨_,cl,_⟩ := hl
  obtain ⟨_,co,_⟩ := ho
  obtain ⟨_,cm,_⟩ := hm
  exact ⟨⟨_,cl⟩,⟨_,co⟩,⟨_,cm⟩⟩

theorem encodeChain_spec (e : encodeChain ts qs = some (x,bs)) :
    Chain ts x qs bs := by
  induction qs generalizing x bs with
  | nil => contradiction
  | cons q qs ih =>
    rw [encodeChain] at e
    split at e
    next valid =>
      have values : Values (codes q) q (extras q) :=
        values_encoding.mpr ⟨valid.1,valid.2,rfl,rfl⟩
      split at e
      next empty =>
        subst qs
        obtain ⟨⟨_,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp e
        cases eq
        exact .last (previous_spec got).1 values
      next =>
        obtain ⟨⟨_,_⟩,suffix,more⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨⟨_,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        obtain ⟨act,move⟩ := previous_spec got
        exact .more act values move (ih suffix)
    next => contradiction

theorem encodePayload_valid (size : TablesSized ts) (got : encodePayload ts qs = some xs) :
    Payload ts qs.length qs xs := by
  obtain ⟨⟨x,b⟩,path,done⟩ := Option.bind_eq_some_iff.mp got
  cases done
  have chain := encodeChain_spec path
  exact ⟨rfl,_,_,_,initial_encoding.mpr ⟨chain.start size,rfl⟩,chain,rfl⟩

theorem payload_roundtrip (size : TablesSized ts) (got : encodePayload ts qs = some xs) :
    decodePayload ts qs.length xs = some qs :=
  payload_exact.mpr (encodePayload_valid size got)

theorem defaults_size : TablesSized defaults :=
  ⟨build_size ..,build_size ..,build_size ..⟩

def Defaultable (q : Sequence) := sized q ∧ 0 < q.offset ∧ q.offset < 2^29

theorem previous_exists {q : Sequence} (ok : Defaultable q) (bound : y.Below defaults) :
    ∃ z, previous defaults (codes q) y = some z := by
  obtain ⟨⟨l,m,n⟩,pos,off⟩ := ok
  have ll : (codes q).ll < 36 := Band.find_lt lit_valid (Nat.zero_le _) (by omega)
  have ml : (codes q).ml < 53 := Band.find_lt match_valid m (by omega)
  have ofc : (codes q).off < 29 := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr off
  have any {t : Table} {s z : Nat} (layout : t.Layout s) (le : z < 2^t.log) :
      ∃ pair, t.linear s z = some pair := by
    obtain ⟨_,_,h,_⟩ := Table.index_exists layout le
    exact ⟨_, (Table.index_eq_linear layout le).symm.trans h⟩
  obtain ⟨⟨_,_⟩,a⟩ := any (ll_layout ll) bound.1
  obtain ⟨⟨_,_⟩,b⟩ := any (of_layout ofc) bound.2.1
  obtain ⟨⟨_,_⟩,c⟩ := any (ml_layout ml) bound.2.2
  simp [previous, defaults,a,b,c]

theorem default_chain (ne : qs ≠ []) (ok : ∀ q ∈ qs, Defaultable q) :
    ∃ z, encodeChain defaults qs = some z := by
  induction qs with
  | nil => contradiction
  | cons q qs ih =>
    have top := ok q (List.mem_cons_self ..)
    rw [encodeChain,ite_eq_left ⟨top.1,top.2.1⟩]
    by_cases e : qs = []
    · obtain ⟨⟨_,_⟩,h⟩ := previous_exists (y := zero) top
        ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
      simp only [e,↓reduceIte,h,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      exact ⟨_,rfl⟩
    · obtain ⟨⟨y,bs⟩,tail⟩ := ih e fun t ht => ok t (List.mem_cons_of_mem _ ht)
      obtain ⟨⟨_,_⟩,h⟩ := previous_exists top ((encodeChain_spec tail).start defaults_size)
      simp [e,tail,h]

theorem default_roundtrip (ne : qs ≠ []) (ok : ∀ q ∈ qs, Defaultable q) :
    ∃ xs, encodePayload defaults qs = some xs ∧ decodePayload defaults qs.length xs = some qs := by
  obtain ⟨⟨x,b⟩,tail⟩ := default_chain ne ok
  have e : encodePayload defaults qs = some (Reverse.finish (initBits defaults x ++ b)) := by
    simp [encodePayload,tail]
  exact ⟨_,e,payload_roundtrip defaults_size e⟩

end RCompress.Zstd.Seq
