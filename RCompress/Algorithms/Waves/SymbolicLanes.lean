import RCompress.Algorithms.Waves.ByteProgram

namespace RCompress.LZ.Wave

/-- An index is local to this issue. A history distance is relative
    to the snapshot taken immediately before this issue. -/
inductive Cell where
  | literal (v : UInt8)
  | history (distance : Nat)
  | lane (index : Nat)
  deriving Repr, BEq, Inhabited, DecidableEq

def seed (i : Nat) : Op → Cell
  | .byte b => .literal b
  | .back d => if d ≤ i then .lane (i-d) else .history (d-i)

def compile (xs : List Op) := xs.zipIdx.map fun (x,i) => seed i x

def Cell.Earlier (h i : Nat) : Cell → Prop
  | .literal _ => True
  | .history d => 0 < d ∧ d ≤ h
  | .lane j => j < i

def Cell.read (h v : Bytes) : Cell → Option UInt8
  | .literal b => some b
  | .history d => h[h.length-d]?
  | .lane j => v[j]?

/-- The byte equations refer to the independently supplied whole
    expansion. No parallel order or path compression is assumed. -/
structure Describes (h v : Bytes) (cells : List Cell) : Prop where
  length : cells.length = v.length
  valid : ∀ i c, cells[i]? = some c →
    Cell.Earlier h.length i c ∧ Cell.read h v c = v[i]?

variable {h v : Bytes} {i : Nat} {op : Op} {xs : List Op} {a : UInt8} {c : Cell}

theorem count (xs : List Op) : (compile xs).length = xs.length := by simp [compile]

theorem lookup (xs : List Op) (i : Nat) :
    (compile xs)[i]? = xs[i]?.map (seed i) := by
  simp only [compile,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add,Option.map_map]
  rfl

theorem history {d : Nat} (fit : i < v.length) (lo : i < d) (hi : d ≤ h.length+i) :
    (h++v.take i)[(h++v.take i).length-d]? = h[h.length-(d-i)]? := by
  rw [List.length_append,List.length_take,Nat.min_eq_left (by omega),
    List.getElem?_append_left (by omega),show h.length+i-d = h.length-(d-i) by omega]

theorem internal {d : Nat} (fit : i < v.length) (lo : 0 < d) (hi : d ≤ i) :
    (h++v.take i)[(h++v.take i).length-d]? = v[i-d]? := by
  rw [List.length_append,List.length_take,Nat.min_eq_left (by omega),
    List.getElem?_append_right (by omega),show h.length+i-d-h.length = i-d by omega,
    List.getElem?_take,ite_eq_left (by omega)]

theorem equation (fit : i < v.length) (given : v[i]? = some a)
    (ok : next (h++v.take i) op = some a) :
    (seed i op).Earlier h.length i ∧ (seed i op).read h v = v[i]? := by
  cases op with
  | byte b => exact ⟨trivial,ok.trans given.symm⟩
  | back d =>
    rw [next] at ok
    split at ok
    next valid =>
      have pos := valid.1
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega)] at valid
      rw [seed]
      split
      next hi =>
        rw [internal fit pos hi] at ok
        exact ⟨show i-d < i by omega,ok.trans given.symm⟩
      next lo =>
        rw [history fit (by omega) valid.2] at ok
        exact ⟨⟨by omega,by omega⟩,ok.trans given.symm⟩
    next => contradiction

theorem description (ok : execute h xs = some v) : Describes h v (compile xs) := by
  refine ⟨(count xs).trans (size ok).symm,?_⟩
  intro i c hit
  rw [lookup] at hit
  obtain ⟨op,atI,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,given,live⟩ := cursor ok atI
  exact equation (List.getElem?_eq_some_iff.mp given).choose given live

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {h v : Bytes} {i : Nat} {op : Op} {xs : List Op} {cells : List Cell}

theorem scalarAt (fit : i < v.length) (safe : (seed i op).Earlier h.length i) :
    next (h++v.take i) op = (seed i op).read h v := by
  cases op with
  | byte => rfl
  | back d =>
    rw [seed] at safe ⊢
    rw [next]
    have len : (h++v.take i).length = h.length+i := by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega)]
    split at safe
    next hi =>
      change i-d < i at safe
      rw [ite_eq_left (by omega),ite_eq_left hi]
      exact internal fit (by omega) hi
    next lo =>
      change 0 < d-i ∧ d-i ≤ h.length at safe
      rw [ite_eq_left (by omega),ite_eq_right lo]
      exact history fit (by omega) (by omega)

theorem fromTokens (len : xs.length = v.length)
    (all : ∀ i x, xs[i]? = some x → next (h++v.take i) x = v[i]?) :
    execute h xs = some v := by
  induction xs generalizing h v with
  | nil =>
    have := List.eq_nil_of_length_eq_zero len.symm
    rw [this];rfl
  | cons op xs ih =>
    cases v with
    | nil => simp at len
    | cons b bs =>
      have first := all 0 op rfl
      simp only [List.take_zero,List.append_nil,List.getElem?_cons_zero] at first
      have tail : execute (h++[b]) xs = some bs := by
        refine ih (Nat.succ.inj len) ?_
        intro i x hit
        rw [List.append_assoc,List.singleton_append]
        exact all (i+1) x hit
      simp [execute,first,tail]

theorem describes_iff : Describes h v (compile xs) ↔ execute h xs = some v := by
  refine ⟨?_,description⟩
  intro spec
  refine fromTokens ((count xs).symm.trans spec.length) ?_
  intro i op hit
  obtain ⟨safe,read⟩ := spec.valid i (seed i op) (by rw [lookup,hit];rfl)
  have gt := (List.getElem?_eq_some_iff.mp hit).choose
  exact (scalarAt (by rw [← spec.length,count];exact gt) safe).trans read

/-- No lane indirection is attempted by this final gather. -/
def gather (h : Bytes) : Cell → Option UInt8
  | .literal b => some b
  | .history d => next h (.back d)
  | .lane _ => none

def ready : Cell → Bool
  | .lane _ => false
  | _ => true

def issue (h : Bytes) (cells : List Cell) := cells.mapM (gather h)

theorem finalRead {c : Cell} (ok : Cell.Earlier h.length i c) (done : ready c) :
    gather h c = c.read h v := by
  cases c with
  | literal => rfl
  | history =>
    rw [Cell.Earlier] at ok
    rw [gather,next,ite_eq_left ok];rfl
  | lane => contradiction

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {h v : Bytes} {cs : List Cell}

theorem allLanes (len : cs.length = v.length)
    (eq : ∀ (i : Nat) c, cs[i]? = some c → gather h c = v[i]?) :
    issue h cs = some v := by
  induction cs generalizing v with
  | nil => rw [List.eq_nil_of_length_eq_zero len.symm];rfl
  | cons c cs ih =>
    cases v with
    | nil => simp at len
    | cons b bs =>
      have first : gather h c = some b := eq 0 c rfl
      have rest : issue h cs = some bs := ih (Nat.succ.inj len)
        (fun i x e => eq (i+1) x e)
      rw [issue,List.mapM_cons,first]
      rw [issue] at rest
      simp [rest]

theorem needs (ok : issue h cs = some v) : cs.all ready := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [issue,List.mapM_cons] at ok
    obtain ⟨b,live,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,done,_⟩ := Option.bind_eq_some_iff.mp tail
    rw [List.all_cons,ih done]
    cases c <;> first | rfl | contradiction

theorem issued (law : Describes h v cs) :
    issue h cs = if cs.all ready then some v else none := by
  split
  next yes =>
    refine allLanes law.length ?_
    intro i c hit
    obtain ⟨safe,eq⟩ := law.valid i c hit
    have done := List.all_eq_true.mp yes c (List.mem_of_getElem? hit)
    exact (finalRead safe done).trans eq
  next no =>
    cases eq : issue h cs with
    | none => rfl
    | some v => exact (no (needs eq)).elim

theorem direct {xs : List Op} (ok : execute h xs = some v) :
    issue h (compile xs) = some v ↔ ∀ i d : Nat, xs[i]? = some (Op.back d) → i < d := by
  rw [issued (description ok)]
  have criterion : (compile xs).all ready ↔ ∀ i d : Nat, xs[i]? = some (Op.back d) → i < d := by
    rw [List.all_eq_true]
    constructor
    · intro yes i d hit
      have e : (compile xs)[i]? = some (seed i (.back d)) := by rw [lookup,hit];rfl
      have h := yes _ (List.mem_of_getElem? e)
      by_cases bad : d ≤ i
      · rw [seed,ite_eq_left bad] at h;contradiction
      · omega
    · intro yes c mem
      obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
      rw [lookup] at atI
      obtain ⟨op,hit,rfl⟩ := Option.map_eq_some_iff.mp atI
      cases op with
      | byte => rfl
      | back d => rw [seed,ite_eq_right (Nat.not_le.mpr (yes _ _ hit))];rfl
  rw [← criterion]
  split <;> simp_all

end RCompress.LZ.Wave
