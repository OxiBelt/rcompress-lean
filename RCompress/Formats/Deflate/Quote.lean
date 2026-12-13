import RCompress.Algorithms.HeaderPieces

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic Wire

structure Proposal where
  info : Metadata
  route : Quote

def Proposal.length (z : Proposal) := 14 + 3*z.info.fields.length + z.route.price

def Proposal.bits (z : Proposal) := z.info.bits ++ render z.info.alphabet z.route.commands

def readCost (table : Array Nat) (i : Nat) := table[i]?.getD 0

def quote (m : Metadata) (xs : List Nat) :=
  let table := (scatter m.fields).toArray
  solve (readCost table) xs

theorem quote_eq (m : Metadata) (xs : List Nat) : quote m xs = solve (prices m) xs := by
  have same : readCost (scatter m.fields).toArray = prices m := by
    funext i
    simp [readCost,prices,PrefixCode.width]
  rw [quote,same]

def prepare (rule : Rule) (b : Books) (fields : List Nat) : Option Proposal := do
  let m ← Dynamic.plan b fields
  if m.valid rule ∧ Legal rule b.literals b.distances then
    let q ← quote m (b.literals ++ b.distances)
    return ⟨m,q⟩
  else none

def best (rule : Rule) (b : Books) (trees : List (List Nat)) :=
  (trees.filterMap (prepare rule b)).minOn? Proposal.length

def send (rule : Rule) (b : Books) (trees : List (List Nat)) :=
  (best rule b trees).map Proposal.bits

variable {b : Books} {rule : Rule} {fields : List Nat} {bs : Bits} {z : Proposal}
  {m : Metadata} {q : Quote} {trees : List (List Nat)} {xs : List Nat}

theorem size_meta (m : Metadata) : m.bits.length = 14 + 3*m.fields.length := by
  simp only [Metadata.bits,List.length_append,low_length,putFields_len]
  omega

theorem quote_spec (hit : solve (prices m) xs = some q) :
    Widths m.alphabet none xs (render m.alphabet q.commands) ∧
    (render m.alphabet q.commands).length = q.price := by
  obtain ⟨valid,len⟩ := (optimal _ _).sound _ hit
  obtain ⟨wire,size⟩ := valid.encode (correspond m)
  exact ⟨wire,size.trans len.symm⟩

theorem quote_best (old : Widths m.alphabet none xs bs) :
    ∃ q, solve (prices m) xs = some q ∧ q.price ≤ bs.length := by
  obtain ⟨rs,valid,rfl⟩ := decode (correspond m) old
  rw [(valid.encode (correspond m)).2]
  exact (optimal _ _).cover _ valid

theorem same_bill (m : Metadata) (xs : List Nat) :
    (solve (prices m) xs).map Quote.price = (DP.optimize m.alphabet none xs).map List.length := by
  have exact := DP.exact m.alphabet none xs
  cases h : solve (prices m) xs with
  | none =>
    cases e : DP.optimize m.alphabet none xs with
    | none => rfl
    | some prior =>
      obtain ⟨_,hit,_⟩ := quote_best (exact.1 prior e)
      rw [h] at hit;contradiction
  | some q =>
    obtain ⟨wire,len⟩ := quote_spec h
    obtain ⟨prior,e,le⟩ := exact.2 _ wire
    obtain ⟨a,hit,bound⟩ := quote_best (exact.1 prior e)
    rw [h] at hit
    cases hit
    rw [e,Option.map_some,Option.map_some]
    exact congrArg some (by omega)

theorem prepared (ok : prepare rule b fields = some z) :
    HeaderSpec rule b z.bits ∧ z.bits.length = z.length ∧ z.info.fields = fields := by
  obtain ⟨m,h,e⟩ := Option.bind_eq_some_iff.mp ok
  rw [Dynamic.plan] at h
  split at h
  next =>
    cases h
    split at e
    next yes =>
      obtain ⟨q,hit,done⟩ := Option.bind_eq_some_iff.mp e
      cases done
      rw [quote_eq] at hit
      obtain ⟨wire,size⟩ := quote_spec hit
      exact ⟨.trees (meta_encoding.mpr ⟨yes.1,rfl⟩) rfl rfl wire yes.2,
        by rw [Proposal.bits,List.length_append,size_meta,size];rfl,rfl⟩
    next => contradiction
  next => contradiction

theorem chosen (hit : best rule b trees = some z) :
    HeaderSpec rule b z.bits ∧ z.bits.length = z.length ∧ z.info.fields ∈ trees := by
  obtain ⟨_,mem,ok⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
  obtain ⟨spec,size,rfl⟩ := prepared ok
  exact ⟨spec,size,mem⟩

theorem compete (mem : m.fields ∈ trees) (ok : m.valid rule)
    (l : b.literals.length = m.literals) (d : b.distances.length = m.distances)
    (valid : Legal rule b.literals b.distances)
    (candidate : Widths m.alphabet none (b.literals ++ b.distances) bs) :
    ∃ z, best rule b trees = some z ∧ z.length ≤ (m.bits ++ bs).length := by
  have first : Dynamic.plan b m.fields = some m := by
    simp only [Dynamic.plan,dite_eq_left m.safe,l,d]
  obtain ⟨q,hit,le⟩ := quote_best candidate
  have included : Proposal.mk m q ∈ trees.filterMap (prepare rule b) := by
    exact List.mem_filterMap.mpr ⟨_,mem,by simp [prepare,first,ok,valid,quote_eq,hit]⟩
  have size : (Proposal.mk m q).length ≤ (m.bits ++ bs).length := by
    rw [List.length_append,size_meta]
    exact Nat.add_le_add_left le _
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem included),
    Nat.le_trans (List.apply_minOn_le_of_mem included) size⟩

theorem cost_equiv (rule : Rule) (b : Books) (fields : List Nat) :
    (prepare rule b fields).map Proposal.length = (Dynamic.attempt rule b fields).map List.length := by
  simp only [prepare,Dynamic.attempt]
  cases plan : Dynamic.plan b fields with
  | none => rfl
  | some m =>
    simp only [Option.bind_eq_bind,Option.bind_some,quote_eq]
    split
    · have le := same_bill m (b.literals ++ b.distances)
      cases new : solve (prices m) (b.literals ++ b.distances) <;>
        cases old : DP.optimize m.alphabet none (b.literals ++ b.distances) <;>
        simp [new,old,Proposal.length,size_meta] at le ⊢
      exact le
    · rfl

private theorem min_map {α : Type} (f : α → Nat) (xs : List α) :
    (xs.minOn? f).map f = (xs.map f).min? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.minOn?_cons,List.map_cons,List.min?_cons,← ih]
    cases xs.minOn? f with
    | none => rfl
    | some y =>
      simp [minOn,Nat.min_def]
      split <;> rfl

theorem equivalent (rule : Rule) (b : Books) (trees : List (List Nat)) :
    (best rule b trees).map Proposal.length =
      (Dynamic.write rule b trees).map List.length := by
  simp only [best,Dynamic.write,min_map,List.map_filterMap,cost_equiv]

theorem exists_best (valid : CountsOK b) (ready : Legal rule b.literals b.distances) :
    ∃ z, best rule b menu = some z ∧
      HeaderSpec rule b z.bits ∧ (Dynamic.write rule b menu).map List.length = some z.bits.length := by
  obtain ⟨bs,hit,_⟩ := write_exists valid ready
  have same := equivalent rule b menu
  rw [hit,Option.map_some] at same
  obtain ⟨z,ok,price⟩ := Option.map_eq_some_iff.mp same
  have spec := chosen ok
  exact ⟨z,ok,spec.1,by rw [hit,spec.2.1,price];rfl⟩

end RCompress.Deflate.Describe
